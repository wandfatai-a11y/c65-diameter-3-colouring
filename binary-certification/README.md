# Binary certification extension

This branch publishes the Lean 23–26 evidence for ordinary C65, generalized C65-G, and ordinary C65 via the identity specialization. The [published RAM theorems](../MAIN_THEOREM.md) are preserved under their existing hypotheses. **Integral binary certification remains open.**

Round 26 constructs [one FinTM2 machine](round26/lean/Round26Controller.lean) that selects a fixed catalogue from a two-bit input tag, runs a boolean-expanded program, and writes its answer. The [Lean inventory](round26/lean/Round26Inventory.lean) identifies 35 source transition classes. Four scalar classes are formally excluded by boolean expansion. Thirty classes have corresponding implemented routes. One missing-body failure is signalled earlier by the compiled catalogue. The [coverage matrix](round26/MATRIZ_COBERTURA_CONTROLADOR.md) records the boundary obligations. Universal source-to-FinTM2 correspondence and an end-to-end cost bound for this interface remain unproved.

## Evidence and reproduction

| Rounds | Lean modules | Evidence |
|---|---:|---|
| 23 | 27 | [Boolean expansion, memory and article boundary](round23/RELATORIO_LEAN_23_D3.md) |
| 24 | 17 | [Physical loader, emitter and exact RAM tariff](round24/RELATORIO_LEAN_24_D3.md) |
| 25 | 12 | [Physical projections, call frames and output header](round25/RELATORIO_LEAN_25_D3.md) |
| 26 | 12 | [Common machine, transition classification and test replay](round26/RELATORIO_LEAN_26_D3.md) |

The [recorded results](round26/RESULTADOS_TESTES.md) contain 21 cases with expected outputs computed by the original source programs. Eight completed and agreed with the source. Thirteen exhausted the fuel or host-time limit. No discrepancy was observed among completed runs. The table reports actual counted transitions and host elapsed times separately. The grouped replayer is executable test instrumentation. The theorem connecting the checked Lean executor to FinTM2 is in [Round26TableAgreement.lean](round26/lean/Round26TableAgreement.lean).

The [source provenance](SOURCE_PROVENANCE.json) maps all 68 byte-identical Lean modules to their archived names and SHA-256 values. Each round's archive manifest is retained for audit. The publication contains one copy of each extension module and reuses the pinned public project and dependencies. Selected historical build and axiom logs and all Round 26 test outcomes are included. Local absolute paths in historical text logs were replaced. The generated ROM is reproduced by the exporter and checked against its official SHA-256. The archive manifests describe the original deliveries, while [MANIFESTO.sha256](MANIFESTO.sha256) describes this publication. Historical reproduction documents that refer to the original ZIP layout should be read alongside these branch-specific instructions.

From the repository root, prepare the Lean 4.19.0 toolchain and the dependencies in `lake-manifest.json`. With Mathlib's cache available, run:

```sh
python3 binary-certification/verify.py \
  --cache /tmp/c65-binary-cache --logs /tmp/c65-binary-logs \
  --build-public --tests
```

Use new directories. The command builds all extension modules, audits the theorem dependencies, regenerates the source fixtures and ROM, and replays the eight completed cases. Python 3 and Node.js are used for the tests. The time- and fuel-limited trials are historical evidence. To repeat those trials, follow the [test instructions](round26/tests/README.md) using the generated ROM and the archived budgets. GitHub Actions status is reported by the [branch workflow](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/workflows/binary-certification.yml?query=branch%3Abinary-certification).

## Resumo em português

A extensão reúne as rodadas 23 a 26 e preserva os três teoremas RAM publicados. Uma máquina FinTM2 comum foi construída e testada. Foram identificadas 35 classes de transição. Quatro classes escalares são excluídas pela expansão booleana, 30 têm rotas implementadas e uma falha é sinalizada mais cedo. A simulação universal entre os programas fonte e a máquina, incluindo seu custo integral, continua em aberto. A [revisão externa](BINARY_CERTIFICATION_REVIEW.md) explicita as obrigações de L14, G05 e G06.
