# Auditoria do modelo computacional

O ponto de partida é o preço efetivo $T$ de uma execução RAM tarifada do artigo. `Round24CostPrice.lean` demonstra a cota inferior da passagem por `Eval` e a unicidade da tarifa dos traços terminados com mesmo código, estado inicial e largura. `Round24CostApplications.lean` usa esse $T$ para C65, C65-G e C65 via identidade.

| Fronteira | Dado operacional | Verificação ou obrigação |
|---|---|---|
| Entrada | Palavra pós-fixa de `listVal (env.map binaryTree)` em pilha Bool. | `expanded_wire_length` compara seu comprimento $L$ ao comprimento $L_0$ usado na cota anterior. $L/24 \le L_0 \le 3L$. `expanded_wire_paid_by_ram` demonstra $L \le 72T$ a partir da tarifa do artigo, que já inclui a inicialização. |
| Carregamento | `Turing.initList` inicia o carregador com essa palavra. O carregador produz as células de `initialize15` e a referência unária à raiz com delimitador. | `load_expanded_environment` dá a execução em até $220(L+1)^2$. O custo inclui cópias e anexações do carregador. Este enunciado termina no controlador do carregador. |
| Heap e controle atingíveis | A expansão usa átomos booleanos, código finito e referências entre células. O comprimento da palavra mista inclui heap e frames. | `paid_expanded_trace` transporta os invariantes e os limites de representação para os prefixos tarifados da execução que termina. |
| Despacho | Os dados de um passo devem ser recuperados da representação física, com casos para leitura, anexação, chamadas e retornos. | A construção do traço global exige a mesma tabela de comando e os mesmos invariantes nas fronteiras de cada passo. |
| Saída | A execução de ponteiros termina em `.ret pointer, []`. A resposta válida vem das células que esse ponteiro referencia. | O heap compartilhado precisa ser lido de acordo com o formato da resposta. `Represents` é uma relação semântica. A contagem de fita exige o percurso operacional e o destino `haltList`. |
| Granularidade | Uma transição FinTM2 executa uma sentença explícita de tamanho limitado pelo código fixo. | `bounded_micro_trace` paga por cada comando elementar usando um fator constante da máquina fixa. |

O protocolo aceita uma codificação externa expandida. Seus símbolos são Bool, com palavras de células e referências construídas explicitamente. Uma conversão física da antiga codificação pré-fixa para esse protocolo seria outro teorema. A comparação de comprimentos é suficiente para transportar uma cota polinomial entre as duas medidas.

## Espaço intermediário e custo

Para cada código fixo, sejam $F$ a constante da expansão e $C$ o coeficiente da passagem para ponteiros. O preço intermediário, somada a inicialização semântica, é limitado por $B=C(3L+FT+1)^{60}$. A prova por determinismo limita o preço de qualquer prefixo pela tarifa do traço completo. A palavra de configuração do prefixo é limitada por uma expressão quadrática em $B+1$, com coeficientes que incluem a constante do código. Assim, o espaço da palavra mista é $O((L+T+1)^{120})$ para o código fixo. Esse preço e esse espaço são propriedades do traço de ponteiros. Os custos de leitura, cópia e mudança de controle em FinTM2 devem ser deduzidos dos comandos executados.

Uma expansão recursiva completa do heap teria risco de duplicação exponencial quando um par aponta duas vezes para o mesmo filho. A máquina usa palavras de referências. Seguir apenas o formato da saída, cobrando cada visita, é uma obrigação distinta de materializar toda a árvore semântica.

Com um orçamento de fita comprovado da forma $A(U+L+1)^k$ para o preço expandido $U$, `absorb_tape_price` demonstra um majorante de grau $60k$ em $T+L+1$. O fator $3$ da mudança de protocolo contribui com o coeficiente externo $3^{60k}$. `absorb_paid_ram` substitui $T+L+1$ por $73(T+1)$ graças à tarifa de inicialização, o que evita uma obrigação de tamanho da entrada em função dos vértices. Com os graus RAM dos artigos, a composição oferece graus externos suficientes $619200k$ e $313200k$ e coeficiente subexponencial $7730941132800k$. Esses valores ainda são condicionais à execução que fornece tal $k$.

## Parada e saída

Uma configuração com `dataStep = none` pode ser um retorno ou uma falha operacional. O traço usado nesta auditoria termina especificamente sem frames e com um ponteiro que representa a resposta da fonte. A composição em FinTM2 precisa produzir `some output` em `haltList`. Rejeição legítima, sucesso com lista vazia e falha de instrução exigem destinos distintos.
## Complemento operacional da saída

A máquina `SIM25.Output.outputMachine` segue a referência raiz mediante a rotina física de projeção e grava o bit de presença. `ordinary_output_short` e `gain_output_short` verificam a palavra do emissor para rejeição ou solução vazia. `ordinary_output_header_micro` cobra também as microinstruções dessa operação. O sucesso não vazio ainda exige seguir as referências da carga e de cada cor, escrever os bits restantes e integrar a parada com o controlador global.

`load_and_project_environment` começa diretamente na palavra serializada e expõe a raiz do primeiro argumento e a raiz do ambiente residual. `dispatch_call_from_stack` parte de uma pilha física de frames e cobra a exposição e o consumo do primeiro registro de chamada até determinar o corpo. As cópias de heap, acessos e parsing nessas ligações aparecem como operações sobre pilhas finitas no traço, com quantidades limitadas nas respectivas provas. Entre esses pontos ainda falta demonstrar a atualização física dos campos vivos ao iniciar ou retomar uma expressão.
