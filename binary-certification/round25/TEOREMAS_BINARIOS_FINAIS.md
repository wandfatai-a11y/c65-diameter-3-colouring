# Estado dos três teoremas binários finais

**A certificação binária integral continua aberta para C65, C65-G e C65 via identidade.** O log de auditoria imprime os enunciados literais dos três teoremas RAM publicados e suas dependências de axiomas.

| Algoritmo | Enunciado RAM preservado | Grau polinomial RAM |
|---|---|---:|
| C65 ordinário | `SmallDiameterColoring.D3C65.c65_time_bound` | 10.320 |
| C65-G | `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` | 5.220 |
| Ordinário via C65-G | `SmallDiameterColoring.D3C65.c65_identity_time_bound22` | 5.220 |

O coeficiente subexponencial RAM suficiente continua sendo 128.849.018.880 na convenção usada pelos três teoremas. O refinamento booleano preserva o resultado da fonte, produz o ponteiro final corretamente representado e oferece o majorante da rodada 24 sobre o custo da execução de ponteiros. A rodada 25 liga esse majorante ao tamanho real da palavra pós-fixa e ao custo de inicialização já incluído em $T$.

O limite binário que falta é $B \le A(T+L+1)^c$ para a execução completa de uma única máquina. Se for construída uma execução paga até grau fixo $k\ge 1$ no preço expandido e na entrada, a composição já demonstrada absorve o custo num grau $60k$ em $T+1$. A substituição na cota dos artigos dá graus suficientes $619200k$, $313200k$ e $313200k$ e coeficiente subexponencial $7730941132800k$. Falta provar um valor de $k$ aplicável aos três traços integrais.

Ao final, o teorema deverá começar em `Turing.initList`, terminar com a palavra da resposta em `Turing.haltList` e usar a mesma coloração materializada pela fonte. O primeiro bit já foi obtido operacionalmente do heap final para os três programas, aplicando os mesmos enunciados de saída à representação `answerVal20` ou `answerVal21`. A travessia e escrita do restante da lista e o despacho completo continuam abertos. Portanto, L14, G05 e G06 conservam a certificação RAM e a lacuna binária.
