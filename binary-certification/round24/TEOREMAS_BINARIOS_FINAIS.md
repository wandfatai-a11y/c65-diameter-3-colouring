# Estado dos três teoremas binários

**Nenhum dos três enunciados de execução binária integral está demonstrado.** Em cada caso, o teorema publicado continua certificando o algoritmo no modelo RAM tarifado. A última coluna identifica a nova ponte compilada até a máquina intermediária de ponteiros.

| Algoritmo | Teorema público preservado | Ponte para a execução com átomos booleanos, usando o custo RAM efetivo |
|---|---|---|
| C65 ordinário | `SmallDiameterColoring.D3C65.c65_time_bound` | `SmallDiameterColoring.SIM24.ordinary_lowered_with_exact_tariff` |
| C65-G | `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` | `SmallDiameterColoring.SIM24.gain_lowered_with_exact_tariff` |
| Ordinário via identidade | `SmallDiameterColoring.D3C65.c65_identity_time_bound22` | `SmallDiameterColoring.SIM24.identity_lowered_with_exact_tariff` |

## Enunciado ainda necessário

Para cada programa fixo, é preciso construir uma FinTM2 com todas as pilhas de alfabeto finito, provar a trajetória da fita de entrada à fita final e vincular o resultado às mesmas respostas dos teoremas publicados. O argumento deve distinguir rejeição, solução vazia, solução não vazia e falha operacional. O limite requerido é $B\le A(T+L+1)^c$ para o traço inteiro. O teorema `fintm2_paid_composition` compõe precisamente as três partes de uma mesma máquina quando os respectivos traços estiverem provados. `bounded_micro_trace` dá a passagem do passo agrupado de FinTM2 para comandos individuais com multiplicador constante nesse programa fixo.

Os graus RAM 10.320, 5.220 e 5.220 e o coeficiente no peso de 128.849.018.880 permanecem como publicados. Para uma simulação integral de grau $c$ em $T+L+1$, os graus externos condicionais são $10320c$, $5220c$ e $5220c$, e o coeficiente subexponencial seria $128849018880c$. A razão é que os comprimentos canônicos têm grau no máximo três no número de vértices, e a nova entrada pós-fixa tem o mesmo comprimento da codificação anterior de cada valor. A medida residual continua sendo a do artigo, após o fechamento.

Se a rota escolhida usar átomos booleanos no heap e demonstrar um custo integral de grau $k\ge1$ com relação ao preço expandido $U$ e ao tamanho da entrada, `absorb_expanded_pointer_budget` fornece a potência composta $60k$ em $T+L+1$. As constantes derivadas seriam graus externos $619200k$ e $313200k$ e coeficiente $7730941132800k$. Essa substituição é condicional ao traço completo e a seus custos de entrada e saída.

## Prova específica que falta

1. Para cada transição alcançável do programa escolhido, provar um traço do controlador FinTM2 comum entre as representações de entrada e saída, preservando as pilhas da fronteira, os endereços vivos e o código estático. A execução RAM ou uma chamada do interpretador Lean não serve de transição desse controlador.
2. Após o carregamento já demonstrado, instalar o modo inicial e transferir o heap e a raiz ao laço de despacho. Na rota expandida, fixar se a entrada é o fio da árvore booleana ou demonstrar a conversão paga do fio natural. A primeira leitura após o carregamento já possui traço comum.
3. Seguir a espinha da resposta materializada no heap final e entregar os códigos de cor ao emissor ou escrevê-los no mesmo controlador. O emissor verificado recebe uma palavra já materializada.
4. Instanciar o lema de composição com esses traços reais, cobrar todas as transferências e usar os três teoremas originais para a cota global.
