# Controlador binário do C65 e C65-G

O caminho escolhido usa o programa com átomos booleanos da rodada 23 e as operações de pilha FinTM2 da rodada 24. Os códigos dos três programas e as relações com os respectivos executores RAM continuam preservados em `base24`.

A entrada proposta é `Loader.wire (listVal (env.map binaryTree))`. As instâncias incluem três argumentos, inclusive as tabelas de restrições no caso de C65-G. O custo do carregador começa em `Turing.initList`. Uma conversão física em fita da codificação prefixada anterior ainda precisaria de prova caso esse formato fosse obrigatório.

## Trechos do mesmo desenho operacional

| Trecho | Entradas e saídas físicas | Enunciado |
|---|---|---|
| Par | Palavra de célula para duas referências delimitadas. As partes não consumidas da palavra são preservadas. | `SIM25.Dispatch.split_pair` |
| Projeção | Heap em bits e uma referência para duas referências. O heap é preservado. | `SIM25.Dispatch.heap_projection_run` |
| Falha de projeção | Referência inválida ou célula diferente de par para parada com sinal de falha na rotina local. | `SIM25.Dispatch.heap_projection_fault` |
| Instruções fonte | O mesmo trecho fornece `.fst`, `.snd` e `.var 0` com correspondência ao `dataStep`. | `SIM25.Dispatch.projection_data_step`, `SIM25.Dispatch.variable_zero_data_step` |
| Chamada | Registro exposto para o endereço de código de um corpo encontrado no catálogo fixo. O restante da pilha usada pelo leitor é preservado. | `SIM25.Control.source_call_record_run` |
| Pilha de frames | A primeira palavra delimitada é extraída da representação externa da pilha. | `SIM25.Control.outer_record_run` |
| Resposta | O leitor de pares roda efetivamente a partir do ponteiro final e escreve o bit de presença em uma pilha separada. Rejeição e coloração vazia coincidem integralmente com a palavra do emissor. | `SIM25.Output.pair_header_run`, `SIM25.Output.ordinary_output_short`, `SIM25.Output.gain_output_short` |

Os prefixos de nome acima são relativos a `SmallDiameterColoring`. A arquitetura usa portas de pilhas para ligar as rotinas reais ao destino de retorno escolhido. `Round25OutputHeader` incorpora a própria máquina de projeção de `Round25DispatchReadPair`. A tarifa dela tem uma cota explícita em microinstruções em `ordinary_output_header_micro`. A rotina de saída recebe heap serializado e referência delimitada. A hipótese `Represents` serve à prova de interpretação, e os bits são obtidos das células.

## Interface ainda aberta

A execução integral requer uma representação única da fronteira `Config` em pilhas, com endereçamento do código fixo, modo, ambiente e pilha de frames. Para o próximo passo concreto, a transição de `.var (i+1)` deve reutilizar a projeção pelo endereço da cauda, reiniciar o leitor na mesma representação física e provar o custo inclusive da limpeza e movimentação das pilhas. Em paralelo, as chamadas precisam inserir e restaurar todos os campos vivos. Remover o frame de chamada e localizar o corpo cobre só a entrada no procedimento. O controlador ainda precisa tratar construção de argumentos, pares e alocação, desvios, despachos de instrução, resgate do ambiente de retorno e fluxo de parada global.

A extração da resposta de sucesso não vazia ainda requer seguir a referência da carga do par expandido e depois a espinha da lista. A cada elemento é preciso reter a referência da cauda, recuperar o código da cor e gravar seus dois bits na ordem correta. A saída curta já tem limite de custo; a extensão do laço deve cobrar todas as visitas e a escrita, preservando o heap compartilhado.

### Entrada até primeiros argumentos

`SIM25.Input.load_and_project_environment` liga o carregador físico à projeção da raiz em uma única FinTM2. A execução parte diretamente da palavra pós-fixa de um ambiente não vazio. Ela chega ao rótulo `.ready` com o heap nos mesmos bits, uma referência ao primeiro argumento expandido e uma ao restante do ambiente expandido. Uma permutação de portas evita cópia adicional na passagem. O majorante inclui tanto a inicialização quanto a leitura e a extração. Para os três programas publicados, a palavra de entrada já tem um ambiente de três argumentos. O próximo modo deve usar essas referências para iniciar o laço do programa.

### Consumo de um frame de chamada

`SIM25.Control.dispatch_call_from_stack` liga a extração da palavra externa à leitura do registro e à busca no catálogo, partindo da codificação física `InputEncoding10.words` da pilha. O traço preserva a cauda codificada, chega à posição estática exata do corpo e tem majorante explícito. A atualização dos campos vivos para entrar no procedimento e reinstalar a configuração de avaliação permanece como obrigação global.
