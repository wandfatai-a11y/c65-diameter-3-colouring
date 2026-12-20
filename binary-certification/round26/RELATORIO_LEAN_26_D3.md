# Relatório Lean 26 — controlador binário comum

**Foi construída uma única FinTM2 para os três programas. A certificação binária integral continua aberta.** A máquina lê a palavra serializada, executa o programa selecionado, percorre o heap de saída, escreve a lista completa de cores e para. Os três teoremas RAM publicados permanecem como na base oficial.

## O que foi construído e verificado

- `commonMachine` instancia um controlador de 96 pilhas de símbolos Bool sobre os catálogos fixos dos três programas expandidos. O prefixo da entrada seleciona o catálogo da variante. A compilação da ROM ocorre uma única vez. A avaliação da entrada usa transições locais FinTM2.
- A máquina lê índices positivos no ambiente, instala e restaura frames, forma listas de argumentos, chama procedimentos, aloca células e retém referências compartilhadas. O caminho de sucesso emite todos os códigos de cor. O caminho de falha deixa sinal próprio separado da resposta de rejeição.
- O Lean verificou a exaustividade dos 35 casos da fonte e a exclusão de quatro casos escalares pela expansão booleana. A matriz identifica 30 rotas correspondentes na máquina e uma falha por corpo ausente sinalizada mais cedo. O fechamento da fronteira fonte → FinTM2 nesta ABI ainda tem zero linhas provadas integralmente em correção e zero linhas com custo integral demonstrado.
- `checked_halt_tapes_real` relaciona a execução verificada da mesma ROM, com verificação de PC, ao traço exato de `Turing.initList` até `Turing.haltList` quando os bancos auxiliares terminam vazios. `binary_micro_bound` limita a execução em até quatro microinstruções por passo agrupado. `billed_wire_heap` limita a representação unária do heap pela tarifa de um prefixo da fonte.

## Próximas obrigações concretas

1. Demonstrar que a leitura pós-fixa aceita toda entrada canônica expandida e produz a representação física do estado inicial. As provas de comprimento da rodada 25 continuam aplicáveis, com acréscimo fixo de dois bits. A nova fita usa registros do mais recente ao mais antigo. Essa decisão simplifica a alocação física e exige provar a correspondência do parser e das consultas nessa ordem.
2. Construir e provar a relação entre o estado da fonte e as pilhas do controlador. O caso de prova que une várias obrigações é `.eval/.var i` para $i>0$, com busca de cauda, restauração do prefixo da fita e instalação do modo de retorno. O retorno de argumento e a entrada em procedimento exigem correção da compactação e relocação do catálogo, bem como conservação dos campos vivos de cada frame. A falha por corpo ausente é antecipada nesta implementação. É preciso mostrar que esse caso não ocorre nos três programas ou alinhar os passos da falha.
3. Demonstrar que, para o heap que satisfaz `Represents`, o laço do emissor escreve a palavra da coloração reconstruída e limpa a fita de trabalho. A implementação escrita e os testes que percorrem uma lista inteira já eliminam a antiga lacuna de implementação da emissão.
4. Provar o majorante efetivo $B\le A(T+L+1)^c$ para os três traços inteiros e instanciar a composição publicada. O fator de profundidade da instrução é demonstrado. A quantidade de comandos pelo caminho alcançável ainda precisa da cota operacional. L14, G05 e G06 permanecem certificados em RAM.

## Preservação e limites da evidência

A extração foi conferida contra os 980 hashes da rodada 25, e a revisão pública e dependências Lake foram verificadas. Os originais e os históricos permanecem na árvore `base25/`. A reprodução da extensão foi feita com Lean 4.19.0, commit `6caaee842e94`, Lake 5.0.0 e Mathlib fixado em `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Não houve alteração nos artigos públicos ou publicação.

As rotinas recursivas de preparação do catálogo e de montagem da ROM são executáveis. A prova de simulação da fonte ainda deve caracterizar os resultados dessa preparação. O auditor enumera e consulta os teoremas de correção realmente declarados. As fronteiras testadas, as provas universais de partes e a complexidade do traço inteiro são escopos distintos.

## Resultados da reprodução entregue

Foram compilados 12 módulos, incluindo o módulo de auditoria. Os 24 comandos finais terminaram com código zero. O tempo total foi de 125.7 segundos. A auditoria consultou 270 declarações da extensão e os três teoremas RAM. Todas as dependências axiomáticas reportadas pertencem à lista `propext`, `Classical.choice` e `Quot.sound`.

[Comandos e códigos de saída](logs/clean_20261220_143227/commands.json) · [Resumo de reprodução e dependências](logs/clean_20261220_143227/summary.json) · [Relatório de axiomas](AXIOM_REPORT.md)

## Resultados da mesma máquina nas instâncias

A suíte comum reuniu 21 instâncias com saídas fonte calculadas. 8 terminaram com a palavra esperada e a fita auxiliar limpa. Houve 3 casos com combustível esgotado e 10 com limite de tempo. Divergências observadas entre respostas terminadas e a fonte: 0. Os casos sem parada observada permanecem inconclusivos. O piloto com o catálogo pequeno verificou chamadas aninhadas, índices positivos e a emissão de várias cores no mesmo caminho de entrada e saída. A [tabela de testes](RESULTADOS_TESTES.md) registra cada caso, duração e contagem.
