# Resultados dos testes

A ROM de teste, regenerada a partir da compilação limpa, tem 1.473.496 instruções. SHA-256 `2599fde0eb369702c9cb67ea75a4a5356c7ceb3db5c1ed15fac371e32ba8bf42`.

As três entradas vazias foram cruzadas com o reprodutor de transição unitária. As outras linhas usam a reprodução agrupada com inspeção dos ciclos físicos. A contagem exibida para testes concluídos inclui a instrução final de parada.

## Matriz principal

Limite de 4,000,000,000,000 transições e 200 segundos de tempo hospedeiro por caso.

| Caso | Resultado | Palavra | Transições | Tempo hospedeiro (s) |
|---|---|---|---:|---:|
| `o-empty` | Concluído, saída igual à fonte | `1` | 1,512,258,242 | 1.053 |
| `g-empty` | Concluído, saída igual à fonte | `1` | 4,869,264,969 | 1.443 |
| `i-empty` | Concluído, saída igual à fonte | `1` | 8,597,928,116 | 1.668 |
| `o-unsat-edge-same-singleton` | Concluído, saída igual à fonte | `0` | 297,978,232,563 | 34.256 |
| `g-unsat-edge-same-singleton` | Limite de tempo | — | — | 200.029 |
| `i-unsat-edge-same-singleton` | Limite de tempo | — | — | 200.031 |
| `o-sat-edge-singleton-propagation` | Limite de tempo | — | — | 200.022 |
| `g-sat-edge-singleton-propagation` | Limite de tempo | — | — | 200.026 |
| `i-sat-edge-singleton-propagation` | Limite de tempo | — | — | 200.024 |
| `o-sat-triangle-three-colors` | Combustível esgotado | — | 4,000,000,000,000 | 190.666 |
| `g-sat-triangle-three-colors` | Limite de tempo | — | — | 200.022 |
| `i-sat-triangle-three-colors` | Combustível esgotado | — | 4,000,000,000,000 | 186.38 |

[Log processável completo](tests/grouped_final.json).

## Controles adicionais

Limite de 1,500,000,000,000 transições e 120 segundos de tempo hospedeiro por caso.

| Caso | Resultado | Palavra | Transições | Tempo hospedeiro (s) |
|---|---|---|---:|---:|
| `o-one-forced-color` | Concluído, saída igual à fonte | `101` | 142,805,038,368 | 32.49 |
| `g-one-forced-color` | Limite de tempo | — | — | 120.03 |
| `i-one-forced-color` | Limite de tempo | — | — | 120.029 |
| `o-one-empty-domain` | Concluído, saída igual à fonte | `0` | 1,615,782,327 | 1.007 |
| `g-one-empty-domain` | Concluído, saída igual à fonte | `0` | 28,950,976,238 | 6.229 |
| `i-one-empty-domain` | Concluído, saída igual à fonte | `0` | 74,188,538,450 | 13.523 |
| `o-edge-two-forced-colors` | Limite de tempo | — | — | 120.031 |
| `g-edge-two-forced-colors` | Combustível esgotado | — | 1,500,000,000,000 | 107.541 |
| `i-edge-two-forced-colors` | Limite de tempo | — | — | 120.028 |

[Log processável completo](tests/grouped_additional.json).

O teste com chamadas aninhadas e variáveis de índices 1 e 2 terminou em 199.510 passos FinTM2 pelo executor Lean com PC verificado. O teste de entrada malformada deixou sinal de erro. Na própria máquina comum, o seletor inválido `11` parou com sinal de falha no banco 8 e palavra de saída vazia.

O teste do emissor isolado escreveu os códigos das cores `[2,0,1,2]` em 98.556 passos FinTM2. O controle unitário e o percurso do emissor são provas executáveis de casos de teste. A prova universal de reconstrução na máquina comum permanece em aberto. Nenhum caso de contração B4 foi exercitado.
