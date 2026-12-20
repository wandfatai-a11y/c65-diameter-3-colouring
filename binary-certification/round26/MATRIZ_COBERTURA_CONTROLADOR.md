# Matriz de cobertura do controlador

A enumeração fonte está em `Round26Inventory.lean`, no namespace `SmallDiameterColoring.SIM26.Inventory`. `row_exists` e `rows_nodup` verificam que os 35 identificadores são exaustivos e não repetidos. `classifier_exact` compara o resultado do classificador ao `dataStep` em qualquer configuração. `classifier_covers` verifica que toda configuração tem um único identificador e que o resultado associado distingue avanço, parada legítima e falha. Para o programa expandido, `reachable_boolean_row` exclui os quatro identificadores aritméticos e inclui todos os demais casos em uma lista de 31 linhas. Essa lista inclui casos diagnósticos para configurações malformadas. A pertinência à lista demonstra cobertura da classificação, sem afirmar que cada caso é atingido pelos três algoritmos.

## Interfaces de fronteira

`E` indica heap, ambiente, código e pilha correspondentes ao modo `.eval`. `A` indica heap, ambiente, segmento de argumentos e pilha em `.args`. `Q` indica heap, referência de argumentos e pilha em `.retArgs`. `R` indica heap, referência devolvida e pilha em `.ret`. `O` designa início da etapa de saída com pilha de frames vazia. `F` designa estado diagnosticado como falha. Durante uma operação, as células existentes mantêm seus identificadores; novas células recebem endereço crescente. A representação física usa bancos de palavras unárias delimitadas e heap serializado do mais recente ao mais antigo. Cada linha requer o respectivo invariante de fronteira, inclusive o conteúdo dos bancos vivos e a reinicialização dos bancos temporários quando necessário.

A coluna de procedimento identifica a rota implementada no controlador comum, a menos que o caso esteja excluído ou que seu tratamento precoce esteja indicado. Uma prova histórica listada cobre seu fragmento sob a interface da rodada correspondente. A adaptação ao invariante desta máquina e a cota paga dessa transição são obrigações explícitas. `P` significa prova ou cota pendente para a fronteira comum; `X` significa caso formalmente excluído pelo invariante booleano.

| ID fonte | Operação binária e procedimento | Entrada | Saída exigida | Correção histórica ou obrigação | Custo comum |
|---|---|---|---|---|---|
| `varZero` | Ler ambiente, extrair cabeça no catálogo `evaluateRow` | E, índice zero, célula par | R com referência da cabeça | `variable_zero_data_step`; adaptação P | P |
| `varNext` | Seguir caudas por índice e ler cabeça em `evaluateRow` | E, índice positivo e lista longa suficiente | R com referência da posição | P | P |
| `varFault` | Detectar ausência de par antes do fim de uma consulta em `evaluateRow` | E, lista curta ou inválida | F | `heap_projection_fault` cobre teste local; adaptação P | P |
| `literal` | Alocar átomo no braço `evaluateRow` | E, literal 0 ou 1 | R com nova referência | `reachable_literal_le_one`; alocação comum P | P |
| `nilValue` | Escrever referência zero em `evaluateRow` | E | R com zero | P | P |
| `pairPush` | Empilhar `.pairLeft` e instalar código esquerdo em `evaluateRow` | E, par de expressões | E com ambiente preservado | P | P |
| `fstPush` | Empilhar `.fst` em `evaluateRow` | E | E com expressão filha | P | P |
| `sndPush` | Empilhar `.snd` em `evaluateRow` | E | E com expressão filha | P | P |
| `nilPush` | Empilhar `.isnil` em `evaluateRow` | E | E com expressão filha | P | P |
| `binPush` | Instalar operação escalar | E com `.bin` | X | X | X |
| `itePush` | Salvar ramos e ambiente em `evaluateRow` | E | E com expressão condicional | P | P |
| `bindPush` | Salvar corpo e ambiente em `evaluateRow` | E | E com expressão ligada | P | P |
| `callPush` | Empilhar chamada e instalar código dos argumentos em `evaluateRow` | E | A com o ambiente atual | P | P |
| `argsNil` | Registrar lista vazia em `stepArgs` | A, cauda de código vazia | Q com zero | P | P |
| `argsCons` | Salvar código residual e ambiente, avaliar cabeça em `stepArgs` | A, lista não vazia | E com frame `.argsHead` | P | P |
| `argsCollect` | Alocar par cabeça/cauda em `returnArgs` | Q, frame `.argsTail` | Q com nova referência e cauda de frames | P | P |
| `callEnter` | Consumir frame e consultar catálogo em `returnArgs` | Q, procedimento encontrado | E com corpo, argumentos como ambiente e cauda de frames | `dispatch_call_from_stack`; instalação e adaptação P | P |
| `callMissing` | Codificar erro como opcode 12 em `addExpr`, encaminhar por `dispatchOn` | A fonte chega a Q quando o procedimento é ausente; a máquina recusa a chamada em E | F | P; provar que um catálogo dos programas publicados não alcança chamada sem corpo para simulação passo a passo | P |
| `argsFault` | Detectar frame ausente ou inadequado em `returnArgs` | Q, topo diferente de `.call` e `.argsTail` | F | P | P |
| `done` | Transmitir ponteiro ao modo de saída em `returnValue` | R, pilha vazia | O com heap e referência | P | P |
| `pairSwitch` | Retomar expressão direita e memorizar esquerda em `returnValue` | R, topo `.pairLeft` | E com ambiente restaurado e `.pairRight` | P | P |
| `pairBuild` | Alocar par em `returnValue` | R, topo `.pairRight` | R com nova referência | P | P |
| `fstRead` | Ler par e copiar primeira referência em `returnValue` | R, topo `.fst`, célula par | R com primeira referência | `projection_data_step`; adaptação P | P |
| `fstFault` | Acionar falha de leitura/projeção em `returnValue` | R, topo `.fst`, ausência de par | F | `heap_projection_fault`; adaptação P | P |
| `sndRead` | Ler par e copiar segunda referência em `returnValue` | R, topo `.snd`, célula par | R com segunda referência | `projection_data_step`; adaptação P | P |
| `sndFault` | Acionar falha de leitura/projeção em `returnValue` | R, topo `.snd`, ausência de par | F | `heap_projection_fault`; adaptação P | P |
| `nilTest` | Testar referência zero e alocar átomo em `returnValue` | R, topo `.isnil` | R com nova referência booleana | P | P |
| `binSwitch` | Restaurar ambiente para expressão direita escalar | R, topo `.binLeft` | X | X | X |
| `binApply` | Ler dois átomos e aplicar operação escalar | R, topo `.binRight`, dois átomos | X | X | X |
| `binFault` | Detectar operando escalar inválido | R, topo `.binRight`, leitura inválida | X | X | X |
| `iteSelect` | Ler átomo e instalar código do ramo em `returnValue` | R, topo `.ite`, célula booleana | E com ambiente restaurado e ramo correto | P | P |
| `iteFault` | Detectar célula ausente ou não atômica em `returnValue` | R, topo `.ite`, leitura inválida | F | P | P |
| `bindInstall` | Alocar par entre valor e ambiente em `returnValue` | R, topo `.letE` | E com corpo e ambiente ampliado | P | P |
| `argsResume` | Instalar frame `.argsTail` e retomar lista em `returnValue` | R, topo `.argsHead` | A com código residual e ambiente restaurado | P | P |
| `retFault` | Detectar frame incompatível em `returnValue` | R, topo `.call` ou `.argsTail` | F | P | P |

`projection_micro_bound` paga a projeção no desenho da rodada 25. `dispatch_call_from_stack` paga a leitura e o despacho de um frame de chamada em seu formato arquivado. As cotas da última coluna exigem um traço da máquina desta rodada, com o endereço de retorno e a passagem de campos vivos. Os testes de integração devem registrar o identificador de teste, a unidade observada e seu resultado; sua presença não altera as colunas de prova.


## Amarração ao código executável

O laço `runController` seleciona o modo por contagem unária. Os modos 0 e 1 consultam primeiro `fetch` para recuperar o opcode e os operandos em bancos de fita. `evaluateRow` despacha opcodes 0–9 de expressões. `stepArgs` trata opcodes 10 e 11 de listas de código. Os modos 2 e 3 usam a palavra física no topo do banco de frames. `returnArgs` aceita tags 7 e 9. `returnValue` aceita 0–6 e 8, com caso separado para o banco de frames vazio. O modo final 4 encerra o laço, e `finishController` executa a recuperação e escrita da resposta.

Há 35 classes fonte, quatro excluídas no código expandido, 30 com ponto de operação correspondente no controlador e uma falha sem corpo tratada antecipadamente pelo catálogo. A separação é importante para a futura prova de simulação. No domínio de configurações arbitrárias, a recusa precoce de uma chamada sem corpo pode evitar passos que a fonte executaria para calcular seus argumentos. Os casos usados nos programas efetivos exigem uma prova de fechamento do catálogo para evitar a discrepância. A matriz mantém **zero** linhas com prova universal completa da fronteira fonte → FinTM2 desta rodada e **zero** com cota completa nessa fronteira, mesmo com classificação fonte formalizada, provas físicas de componentes e execução testada.

`table_step_real` e `checker_run_real`, em `Round26TableAgreement.lean`, verificam a correspondência entre o executor de testes da tabela de ROM e o programa FinTM2 em instruções com PC válido. Essa correspondência conserva a fita, inclusive nos casos de transferência com bancos coincidentes. `checked_halt_tapes_real` liga a execução com verificação de PC diretamente a `Turing.haltList`, sob a condição explícita de que as pilhas auxiliares estejam vazias no fim. A instrução de parada limpa o registrador finito. A passagem é útil para interpretar a contagem dos testes. Ela tem como fronteira a tabela de bits, enquanto a matriz acima tem como fronteira a configuração fonte.

## Testes por grupo de transições

A entrada da máquina comum tem um seletor de dois bits antes da palavra serializada. Os catálogos dos três programas são reunidos em uma única tabela, com recolocação dos endereços do programa generalizado e da especialização por identidade. O código das verificações está em `tests/` e cada execução disponível tem contagem no respectivo log.

| Caso observado | Teste e observável | Alcance |
|---|---|---|
| Variáveis de índice positivo, chamadas aninhadas e saídas não vazias | `tests/NestedController.lean` usa referências de posição 1 e 2 e procedimentos aninhados. Verifica a palavra da resposta e a ausência de falha. | Caso de integração do controlador com um catálogo pequeno, usando os mesmos procedimentos do catálogo comum. |
| Entrada malformada | `tests/NestedController.lean` executa uma palavra inválida e observa fita de erro e ausência de resposta. | Distingue a falha de uma resposta legítima de rejeição. |
| Palavra completa de rejeição, lista vazia, cores 0/1/2 e cauda | `Round26OutputTests.lean` exercita o emissor de cores com heap carregado, incluindo referências de lista e casos malformados. | Teste do componente de saída. |
| Algoritmos publicados e origem das respostas esperadas | `Round26Fixtures.lean` e `tests/RunController.lean` geram os casos e as palavras esperadas pelo executor fonte; o mesmo ROM admite os três seletores. | Os logs da suíte identificam as instâncias concluídas e as que ficaram sem desfecho dentro do orçamento. O teste compara o resultado e a contagem, sem inferir correspondência para todas as configurações. |

A cobertura de um teste comprova somente o caminho observado. Para os casos das tabelas em que apenas o teste de grupo é disponível, faltam sondas que identifiquem cada linha efetivamente visitada no traço.


## Resultado das execuções inteiras

A [tabela de resultados](RESULTADOS_TESTES.md) dá o resultado e a contagem de cada tentativa. A máquina comum passou nas três entradas vazias e nos controles de domínio vazio das três variantes. O caso original com uma cor forçada passou. Os casos em que não foi observada parada dentro do orçamento continuam inconclusivos. O teste de integração com catálogo pequeno escreveu múltiplas cores e o emissor isolado também foi testado diretamente em FinTM2. Isso separa o exercício do trecho físico com lista de várias cores da parte ainda não comprovada nos casos maiores dos algoritmos publicados.
