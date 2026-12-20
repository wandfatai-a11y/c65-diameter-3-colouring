# Mapa da certificação binária

| Fronteira | Evidência da rodada | Pendência |
|---|---|---|
| Algoritmos RAM e expansão booleana | `Round24CostApplications` leva a execução RAM tarifada dos três programas ao núcleo booleano. | Relacionar posições da ROM compactada e modos físicos ao programa expandido. |
| Palavra de entrada | `expanded_wire_length`, `expanded_wire_paid_by_ram`; a máquina lê os dois bits de variante e executa o parser pós-fixo. | Prova universal do parser físico para a fita canônica. |
| Inventário fonte | `classifier_covers`, `row_count`, `reachable_boolean_row` em `Round26Inventory`. | Traço local FinTM2 para cada obrigação alcançável. |
| Controlador | `commonMachine` define uma única FinTM2; `checked_halt_tapes_real` liga os resultados do executor Lean ao nível de fita. | Simulação fonte por invariante de heap, argumentos, rotinas, código estático e pilha de frames. |
| Representação e custo | `billed_wire_heap` e `binary_micro_bound`. | Provar a cota das sequências reais produzidas para cada transição e compor globalmente em função de $T$. |
| Saída | `emitAnswer` realiza a emissão completa por referências. | Invariante universal do laço sob `Represents`, prova de custo e conexão com a execução fonte. |

A [matriz de cobertura](MATRIZ_COBERTURA_CONTROLADOR.md) explicita os casos de diagnóstico, retorno e despacho. As descobertas e lacunas históricas continuam em `base25/`.
