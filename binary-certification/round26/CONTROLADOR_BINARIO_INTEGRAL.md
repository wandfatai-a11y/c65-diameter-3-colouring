# Controlador binário comum

O ponto de entrada é `SmallDiameterColoring.SIM26.commonMachine` em `Round26Controller.lean`. A máquina tem 96 pilhas, cada qual com alfabeto Bool, registrador finito `Option Bool` e um contador de programa em um conjunto finito. Dois bits iniciais escolhem o catálogo da variante ordinária (`00`), de ganhos (`01`) ou de identidade (`10`). A palavra seguinte é `SmallDiameterColoring.SIM25.Cost.expandedWire` do ambiente. O prefixo `11` ativa o caminho de falha. Uma falha mantém sinal na pilha 8 e produz pilha de saída vazia. Uma rejeição legítima escreve `0` na pilha 1.

A ROM usa as definições dos três programas públicos. `buildCatalog` gera operandos finitos e associa expressões a códigos; a relocação preserva o formato dos operandos dentro de cada variante. No processamento de entrada, o controlador executa somente instruções de pilha dadas por `finiteMachine`. A preparação da ROM é feita uma vez para os programas fixos. Durante uma execução, a máquina lê bits da fita, consulta a tabela de instruções, movimenta símbolos entre cabeças e usa desvios finitos. O oráculo de comparação empregado na suíte de testes nunca é consultado pela máquina.

| Etapa da máquina | Implementação |
|---|---|
| Entrada | `loadInput` lê a codificação pós-fixa com átomos booleanos. Pares consomem referências da pilha de operandos, alocam uma célula e salvam o endereço retornado. |
| Avaliação | `runController` seleciona os quatro modos. `evaluateRow` lê instruções catalogadas e empilha os campos de continuação. `variableCode` repete a leitura da cauda até o índice pedido. |
| Argumentos e chamada | `stepArgs` e `returnArgs` percorrem os argumentos, acumulam a lista no heap e instalam sua referência e o PC do corpo. |
| Retorno | `returnValue` desempilha o registro, recupera campos, restaura o modo e o PC, e detecta o retorno global com pilha vazia. |
| Emissão | `emitAnswer` segue a raiz expandida e a sequência de ponteiros da lista. Escreve o bit de presença e os dois bits de cada cor em ordem. |
| Parada | O caminho normal limpa as pilhas auxiliares e reinicializa o registrador finito. O caminho de erro preserva o sinal da pilha 8. |

## O que a prova cobre

`Round26Inventory` enumera e classifica todos os casos de `dataStep`. `Round26TableAgreement` demonstra a correspondência entre a execução com PC verificado e os passos da mesma FinTM2, incluindo a parada final. `checked_halt_tapes_real` conclui a configuração pública `Turing.haltList` quando o traço observado termina com as pilhas auxiliares limpas. Essa correspondência é entre dois executores da ROM. A correspondência universal entre a fonte Lean e a ROM ainda depende de uma relação de simulação dos modos, código, heap, frames e pilhas externas.

A implementação da fita do heap conserva referências de uma posição segundo a ordem de alocação. A fita é organizada do registro mais recente ao mais antigo para permitir a inclusão local de um novo registro. A disposição física difere da dos fragmentos de heap das rodadas anteriores. As provas das rodadas 23–25 permanecem preservadas. Os invariantes semânticos do heap e os preços anteriores são reutilizados. A ligação de cada macro da nova disposição ao passo da fonte ainda precisa ser demonstrada.

A entrada é a palavra expandida pós-fixa já certificada quanto ao tamanho, com dois bits de seleção. A execução do novo carregador usa esse formato diretamente. Falta provar a relação do parser universal com o inicializador fonte para a nova fita, bem como instalar o primeiro modo sob o mesmo invariante certificado. Uma máquina que aceite também a codificação prefixada anterior precisaria de transcodificação ou outro parser.

