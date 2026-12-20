# Teoremas binários finais

**Os três teoremas binários integrais permanecem pendentes.** Existe uma definição executável da FinTM2 comum. A prova para execuções com PC verificado reproduz exatamente seus passos e sua configuração final, sob a condição de limpeza de pilhas. O elo que continua em aberto é a simulação total e tarifada dos programas fonte nessa FinTM2.

| Programa | Teorema público preservado | Grau RAM |
|---|---|---:|
| C65 ordinário | `SmallDiameterColoring.D3C65.c65_time_bound` | 10.320 |
| C65-G | `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` | 5.220 |
| C65 pela identidade | `SmallDiameterColoring.D3C65.c65_identity_time_bound22` | 5.220 |

A cota subexponencial RAM conserva o coeficiente suficiente 128.849.018.880. Se o traço físico completo tiver grau absoluto $k$ em relação ao preço de expansão e ao comprimento da entrada, `absorb_paid_ram` absorve essa passagem por um grau $60k$ em $T+1$. Isso daria graus externos de $619200k$, $313200k$ e $313200k$ e coeficiente subexponencial $7730941132800k$. O prefixo de dois bits apenas muda constantes. Nenhum valor de $k$ foi demonstrado para o traço completo.

Para fechar os enunciados, a relação entre a fonte e a fita deve ser inicializada pelo parser, preservada em cada despacho, e usada para concluir que o percurso do heap escreve exatamente a solução reconstruída da fonte. Então é preciso limitar o custo total da mesma execução em $T+L+1$ com grau absoluto.
