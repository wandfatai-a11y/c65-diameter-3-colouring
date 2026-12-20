// Fast replay of the explicit FinTM2 table produced by RunController.lean.
// This runner is an independent implementation used for testing.
const fs = require('fs');
const [, , romPath, word, fuelText] = process.argv;
const fuel = Number(fuelText);
if (!Number.isSafeInteger(fuel) || fuel < 0 || !/^[01]*$/.test(word))
  throw Error('expected ROM path, a bit string, and safe integer fuel');

const rom = fs.readFileSync(romPath, 'utf8').trimEnd().split(/\r?\n/);
const table = new Uint32Array((rom.length - 1) * 5);
for (let index = 1; index < rom.length; index++) {
  const fields = rom[index].split(' ').map(Number);
  if (fields.length > 5 || fields.some(n => !Number.isSafeInteger(n) || n < 0 || n > 0xffffffff))
    throw Error('malformed ROM row ' + index);
  table.set(fields, 5 * (index - 1));
}
let pc = Number(rom[0]);
const labels = rom.length - 1;
if (!Number.isInteger(pc) || pc < 0 || pc >= labels)
  throw Error('entry outside the ROM');
const targetOffsets = [[],[1],[3],[2],[3],[2,3],[2,3],[3,4]];
for (let row = 0; row < labels; row++) {
  const base = 5 * row;
  const offsets = targetOffsets[table[base]];
  if (!offsets || offsets.some(k => table[base + k] >= labels))
    throw Error('invalid static target in row ' + row);
}
const stacks = Array.from({length: 96}, () => []);
stacks[0] = Array.from(word, Number).reverse();
let steps = 0;
let halted = false;
for (; steps < fuel; steps++) {
  const base = 5 * pc;
  const op = table[base];
  const a = table[base + 1];
  const b = table[base + 2];
  const c = table[base + 3];
  const d = table[base + 4];
  if (op === 0) { halted = true; break; }
  switch(op) {
    case 1: pc = a; break;
    case 2: stacks[a % 96].push(b); pc = c; break;
    case 3: stacks[a % 96].pop(); pc = b; break;
    case 4: {
      const value = stacks[a % 96].pop() ?? 0;
      stacks[b % 96].push(value);
      pc = c;
      break;
    }
    case 5: pc = stacks[a % 96].pop() === undefined ? b : c; break;
    case 6: pc = stacks[a % 96].length === 0 ? b : c; break;
    case 7: {
      const tape = stacks[a % 96];
      pc = tape[tape.length - 1] === b ? c : d;
      break;
    }
    default:
      if (op === undefined) { halted = true; break; }
      throw Error('unknown opcode ' + op + ' at ' + pc);
  }
  if (halted) break;
}
const wordAt = k => stacks[k].reverse().join('');
console.log(JSON.stringify({halted, transitions: steps, output_bits: wordAt(1),
  fault_bits: wordAt(8), clean: stacks.every((t,k) => k === 1 || t.length === 0), pc, row: table.slice(5 * pc, 5 * pc + 5)}));



