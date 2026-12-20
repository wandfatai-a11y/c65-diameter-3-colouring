// Test replayer for the exported finite table. A fast path consumes repeated
// equal bits only after inspecting the complete finite control cycle.
const fs = require('fs');
const [, , romPath, word, fuelText] = process.argv;
const fuel = Number(fuelText);
if (!Number.isSafeInteger(fuel) || fuel < 0 || !/^[01]*$/.test(word))
  throw Error('expected ROM path, bit string and safe integer fuel');
const lines = fs.readFileSync(romPath, 'utf8').trimEnd().split(/\r?\n/);
const table = new Uint32Array((lines.length - 1) * 5);
for (let i = 1; i < lines.length; ++i)
  table.set(lines[i].split(' ').map(Number), (i - 1) * 5);
const tape = Array.from({length: 96}, () => []);
// A positive run holds ones, a negative run holds zeroes. End is the top.
function push(k, bit, count) {
  if (count === 0) return;
  const stack = tape[k], n = stack.length;
  const run = bit ? count : -count;
  if (n && (stack[n-1] > 0) === (run > 0)) stack[n-1] += run;
  else stack.push(run);
}
function pop(k, count) {
  const stack = tape[k], n = stack.length;
  if (!n) return undefined;
  const last = stack[n-1], length = Math.abs(last), bit = Number(last > 0);
  if (length < count) throw Error('fast path must stay in one run');
  if (length === count) stack.pop();
  else stack[n-1] = (last > 0 ? 1 : -1) * (length-count);
  return bit;
}
function head(k) {
  const stack = tape[k];
  return stack.length ? Number(stack[stack.length-1] > 0) : undefined;
}
for (let i = word.length-1; i >= 0; --i) push(0, Number(word[i]), 1);

// Follow one cycle for a nonempty guard with given leading bit. A recognized
// cycle consumes one guard bit, reads no other stack and only appends constant
// runs to the other banks. All guard tests must precede the consumption.
const caches = [new Map(), new Map()];
function cycle(entry, guard, bit) {
  const cache = caches[bit];
  if (cache.has(entry)) return cache.get(entry);
  let pc = entry, consumed = false, width = 0, found = null;
  const pushes = new Map();
  function record(dst, value) {
    if (dst === guard) return false;
    const prior = pushes.get(dst);
    if (prior && prior[0] !== value) return false;
    pushes.set(dst, [value, (prior?.[1] ?? 0) + 1]);
    return true;
  }
  for (;;) {
    if (++width > 20 || pc >= lines.length-1) break;
    const i = 5*pc, op = table[i], a = table[i+1], b = table[i+2], c = table[i+3], d = table[i+4];
    if (op === 1) pc = a;
    else if (op === 2 && record(a % 96, b)) pc = c;
    else if (op === 3 && !consumed && a % 96 === guard) { consumed = true; pc = b; }
    else if (op === 4 && !consumed && a % 96 === guard && record(b % 96, bit)) {
      consumed = true; pc = c;
    } else if (op === 6 && !consumed && a % 96 === guard) pc = c;
    else if (op === 7 && !consumed && a % 96 === guard) pc = bit === b ? c : d;
    else break;
    if (pc === entry) {
      if (consumed) found = [width, Array.from(pushes)];
      break;
    }
  }
  cache.set(entry, found);
  return found;
}

// Linear runs of selects consume one bit per transition, regardless of its
// value. Only forward computation over decreasing ROM labels is needed here.
const rows = lines.length-1;
const spans = new Uint32Array(rows);
const first = new Uint32Array(rows);
let widest = 0;
for (let label = 0; label < rows; ++label) {
  const i = 5*label;
  if (table[i] !== 5) continue;
  const next = table[i+3];
  first[label] = next;
  spans[label] = 1 + (next < label && table[5*next] === 5 &&
    table[i+1] % 96 === table[5*next+1] % 96 ? spans[next] : 0);
  widest = Math.max(widest, spans[label]);
}
const jumps = [first];
for (let stride = 2; stride <= widest; stride *= 2) {
  const preceding = jumps.at(-1);
  const layer = new Uint32Array(rows);
  for (let label = 0; label < rows; ++label)
    if (spans[label] >= stride) layer[label] = preceding[preceding[label]];
  jumps.push(layer);
}

let pc = Number(lines[0]), steps = 0, grouped = 0, halted = false;
while (steps < fuel) {
  if (pc < 0 || pc >= lines.length-1) throw Error('invalid ROM PC ' + pc);
  const i = 5*pc, op = table[i], a = table[i+1], b = table[i+2], c = table[i+3], d = table[i+4];
  if (op === 0) { halted = true; break; }
  const k = a % 96;
  if (op === 5 && spans[pc] >= 2 && tape[k].length) {
    const runLength = Math.abs(tape[k][tape[k].length-1]);
    let n = Math.min(spans[pc], runLength, fuel-steps);
    if (n > 1) {
      pop(k,n);
      steps += n;
      grouped += n;
      for (let level = 0; n; ++level, n >>>= 1)
        if (n & 1) pc = jumps[level][pc];
      continue;
    }
  }
  if ((op === 6 || op === 7) && tape[k].length) {
    const run = tape[k][tape[k].length-1];
    if (Math.abs(run) >= 2) {
      const fast = cycle(pc, k, Number(run > 0));
      if (fast) {
        const [cost, output] = fast;
        const repeats = Math.min(Math.abs(run), Math.floor((fuel-steps)/cost));
        if (repeats > 1) {
          pop(k, repeats);
          for (const [dst, [bit, count]] of output) push(dst, bit, count*repeats);
          steps += cost*repeats;
          grouped += cost*repeats;
          continue;
        }
      }
    }
  }
  ++steps;
  switch (op) {
    case 1: pc=a; break;
    case 2: push(k,b,1); pc=c; break;
    case 3: pop(k,1); pc=b; break;
    case 4: push(b%96,pop(k,1) ?? 0,1); pc=c; break;
    case 5: pc=pop(k,1) === undefined ? b : c; break;
    case 6: pc=tape[k].length ? c : b; break;
    case 7: pc=head(k) === b ? c : d; break;
    default: throw Error('unknown opcode ' + op);
  }
}
const show = k => tape[k].slice().reverse()
  .map(run => (run > 0 ? '1' : '0').repeat(Math.abs(run))).join('');
console.log(JSON.stringify({halted,transitions:steps,grouped,output_bits:show(1),fault_bits:show(8),pc,
  clean:tape.every((stack,k) => k===1 || stack.length===0)}));
