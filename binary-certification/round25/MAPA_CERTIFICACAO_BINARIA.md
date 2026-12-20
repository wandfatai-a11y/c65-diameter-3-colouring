# Mapa da certificação binária

As colunas referem-se ao código fixo dos três algoritmos preservados. Os nomes omitem somente o prefixo `SmallDiameterColoring`.

| Obrigação | Evidência Lean compilada | Pendência para a execução integral |
|---|---|---|
| Expansão booleana | `SIM24.ordinary_lowered_with_exact_tariff`, `gain_lowered_with_exact_tariff`, `identity_lowered_with_exact_tariff` | Refinar o traço de ponteiros em FinTM2. |
| Entrada e alocação inicial | `SIM25.Cost.load_expanded_environment`, `SIM24.Control.load_read_root_quadratic`, `SIM25.Input.load_and_project_environment` | Instalação do modo de avaliação e despacho global. A codificação prefixada anterior ainda carece de transcodificação física se for exigida como protocolo. |
| Preço e tamanho do estado alcançável | `SIM25.Cost.paid_expanded_trace`, `expanded_wire_paid_by_ram` | Provar cada fragmento de fita em função dessas medidas. |
| Projeções e consulta de variáveis | `SIM25.Dispatch.projection_data_step`, `variable_zero_data_step`, `projection_micro_bound` | `.var (i+1)` por iteração física; reinstalação da configuração representada no sucessor. |
| Memória | `SIM25.Dispatch.heap_projection_run`, `heap_projection_fault`; a alocação seguida de leitura já tinha rotina da rodada 24. | Vincular todas as operações de memória, inclusive as alocações dos frames, ao mesmo invariante de fronteira. |
| Catálogo e início de chamada | `SIM25.Control.call_port_run`, `source_call_record_run`, `outer_record_run`, `dispatch_call_from_stack` | Instalar o novo modo, as referências de argumentos e o ambiente; empilhar e recuperar os campos vivos. |
| Desvios e retornos | O traço de ponteiros da rodada 24 já cobre a semântica. | Tabela física encadeada com montagem de argumentos, despacho em código fixo, retorno de funções e distinção global de parada e falha. |
| Emissão | `SIM25.Output.ordinary_output_header`, `gain_output_header`, `ordinary_output_short`, `gain_output_short`, `ordinary_output_header_micro` | Percurso e escrita da lista não vazia. Ligação do heap final do executor ao modo de saída e a uma configuração de parada pública. |
| Composição e complexidade | `SIM24.fintm2_paid_composition` e `SIM25.Cost.absorb_paid_ram` | Traço da mesma FinTM2 para todo o algoritmo e seu custo polinomial efetivo. |


### Casos de transição por fronteira

A origem da lista é `base24/base23/public/SmallDiameterColoring/HeapDataErasure14.lean:59`.

| Transição da fonte | Correspondência física feita | Próxima ligação |
|---|---|---|
| `.eval/.var 0` | Primeira referência extraída do par de ambiente. | Reinstalar o modo `.ret` e seus frames. |
| `.eval/.var (i+1)` | A projeção recupera a cauda como referência. | Repetir `readListData` fisicamente com contador do índice e um invariante de porta à entrada de cada iteração. |
| `.eval/.lit`, `.eval/.nil`, `.ret/.pairRight`, `.ret/.letE`, `.retArgs/.argsTail` | Alocador e leitura são fragmentos anteriores. | Conectar cada campo alocado ao ambiente e ao código da próxima instrução. No programa expandido os literais alcançáveis são booleanos. |
| `.eval/.pair`, `.eval/.fst`, `.eval/.snd`, `.eval/.isnil`, `.eval/.ite`, `.eval/.letE`, `.eval/.call` | Catálogo e formatos de frame são fixos. | Criar cada frame, escrever a referência ao subcódigo e preservar o ambiente do sucessor. |
| `.ret/.fst`, `.ret/.snd` | Projeção e teste do tipo de célula. | Integrar a retirada do frame no invariante global e prosseguir pelo despacho. |
| `.ret/.isnil`, `.ret/.ite` | Há leitura física do heap e representação de átomos booleanos. | Realizar os ramos e preservar os campos de continuação, inclusive a alocação do resultado de `.isnil`. |
| `.args`, `.ret/.argsHead`, `.ret/.pairLeft` | Formato de listas, referências e frame preservado. | Despachar pela forma da lista de código e restaurar ambiente e dados salvos. |
| `.retArgs/.call` | Leitura da pilha, remoção do registro e PC do corpo. | Armazenar explicitamente o ambiente de argumentos e instalar o modo `.eval` com sequência tarifada. |
| `.eval/.bin`, `.ret/.binLeft`, `.ret/.binRight` | Os invariantes de expansão eliminam esses casos do caminho atingível. | Propagar o invariante no controlador integral. |
| `.ret` com pilha vazia ou falha | O traço de ponteiros termina em retorno com pilha vazia; o leitor de pares separa falha local. | Validar o destino global que produz a saída versus erro de instrução e provar a condição final de parada. |
