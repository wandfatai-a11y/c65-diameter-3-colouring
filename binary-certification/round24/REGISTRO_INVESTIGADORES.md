# Registro dos investigadores — rodada 24

Participaram quatro investigadores reais, com três subagentes e o coordenador. As frentes trabalharam simultaneamente durante o desenvolvimento e as compilações incrementais. Nenhum modelo separado foi escolhido explicitamente.

| Unidade | Investigador | Trabalho entregue |
|---|---|---|
| A | `/root/arith24` | Comparação, subtração, normalização e multiplicação em FinTM2 de símbolos Bool. Verificou cotas, parada, pilhas auxiliares e 14 testes. |
| B | `/root/control24` | Roteamento de rótulos e portas de pilhas, transporte entre alocador e leitor, referências delimitadas, leitura de volta e ligação carregamento–consulta da raiz na mesma máquina. |
| C | `/root` | Preservação da base oficial, carregador pós-fixo pago, emissor de resposta, provas de conteúdo, testes, reprodução, auditoria agregada e empacotamento. |
| D | `/root/audit24` | Comparou a expansão com o custo RAM efetivo, compôs traços FinTM2 e microtransições e auditou as divergências com os lemas do artigo. |

A reconciliação usou a interface do carregador da unidade C e a transformação de portas da unidade B para realizar a primeira leitura na mesma máquina. A análise da unidade D passou a usar o preço RAM certificado, em vez do orçamento superior de linguagem. A saída foi mantida em uma fronteira separada, pois nenhuma unidade demonstrou o percurso operacional do heap final ao emissor.
