# Correspondência com os lemas do artigo

O namespace usado é `SmallDiameterColoring`. A rodada 25 preserva as hipóteses, medidas residuais e graus publicados em RAM. A tabela registra o efeito da execução binária sobre os pontos que dependem do modelo.

| Lema | Escopo certificado | Alcance da rodada |
|---|---|---|
| L01 | O terminal usado pela prova executável é 2-SAT por eliminação e canonicalização. SCC é a descrição do algoritmo de referência no manuscrito. | A realização binária só transfere a implementação certificada, portanto não sustenta uma alegação de SCC certificado. |
| L14 | `D3C65.c65_time_bound` dá grau RAM 10.320. | `SIM24.ordinary_lowered_with_exact_tariff` e `SIM25.Cost.paid_expanded_trace` transportam o limite para os prefixos da expansão booleana e a representação mista. O carregamento da entrada pós-fixa tem execução própria. |
| G01 | As hipóteses sobre a representação plana canônica e o diâmetro da sombra forte permanecem no enunciado RAM. | Reconhecer a promessa de diâmetro é uma tarefa distinta. |
| G02 | O Lean cobre os transportes de caminhos usados nas regras B2 e B3. | Um enunciado para caminhos simples arbitrariamente longos tem escopo maior. |
| G05 | `D3C65.Gain.c65g_time_bound` dá grau RAM 5.220. | A entrada plana expandida inclui as tabelas do programa generalizado. `SIM24.gain_lowered_with_exact_tariff` aplica o mesmo transporte de preço. |
| G06 | `D3C65.c65_identity_time_bound22` dá grau RAM 5.220 para a execução por identidade. | `SIM24.identity_lowered_with_exact_tariff` aplica a ponte ao programa de identidade. O grau RAM do algoritmo ordinário continua sendo 10.320. |

L14, G05 e G06 exigem, para certificação integral, um traço da mesma máquina desde a palavra da instância até a resposta, incluindo execução do despachante, materialização física da saída e majorante de custo. Os mecanismos matemáticos das regras e da recorrência permanecem na prova RAM preservada. O carregamento, a cota dos prefixos e a relação com a tarifa publicada são subresultados operacionais separados.

A rodada também fecha a emissão física do bit de presença, incluindo a palavra completa para rejeição e solução vazia, no heap expandido comum aos três programas. Ainda falta a escrita de todas as cores para uma solução não vazia. A correspondência com L14, G05 e G06 permanece parcial no modelo binário.

A entrada de cada programa tem a estrutura coberta por `SIM25.Input.load_and_project_environment`. A ligação entre o carregador e a primeira projeção percorre a mesma máquina física. Os trechos de despacho de chamada e saída usam o mesmo desenho de representação e ainda exigem ligação ao estado global do executor.
