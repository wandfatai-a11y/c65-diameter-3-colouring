# Relatório Lean 25 — C65 e C65-G

**A certificação binária integral permanece aberta nos três algoritmos.** Os limites originalmente demonstrados no modelo RAM tarifado continuam válidos. A rodada fecha etapas concretas em FinTM2 no caminho do controlador e dá uma cota explícita para a absorção do tamanho da entrada e de um futuro overhead de grau fixo.

| Resultado da rodada | Prova |
|---|---|
| Carregamento e primeira projeção do ambiente | `Round25InputEntry.lean` carrega a palavra pós-fixa e executa, na mesma máquina, a leitura da raiz e a separação das referências. A configuração `.ready` expõe em bits o primeiro argumento e o resto, mantendo o heap carregado. |
| Projeção física e seleção de variável zero | `Round25DispatchReadPair.lean` lê a célula, separa os dois endereços e liga o traço aos casos `.fst`, `.snd` e `.var 0`. Seu caminho de erro separa referências inválidas e células de tipo incorreto. `Round25DispatchResource.lean` cobra as microinstruções. |
| Execução da consulta de chamada a partir da pilha | `Round25ControlStack.lean` lê a palavra delimitada do topo da pilha, consome seu registro de chamada e consulta o catálogo finito, preservando a cauda. Com os campos da fonte bem formados, obtém o PC estático do corpo procurado e estabelece a correspondência com a transição fonte. |
| Resposta produzida fisicamente | `Round25OutputHeader.lean` segue a referência do heap booleano e escreve o bit de presença. A palavra obtida já coincide com a resposta inteira de rejeição ou solução vazia. Para sucesso não vazio, os testes e a prova cobrem somente o primeiro bit. |
| Contabilidade do custo | `Round25CostInput.lean` e `Round25CostTrace.lean` comparam as codificações, provam $L\le72T$, tarifam a inicialização e majoram o tamanho de todos os estados no traço de ponteiros certificado. Um overhead físico de grau fixo $k$ sobre esse custo e a entrada pode ser absorvido em grau $60k$ sobre $T+1$. |

## O que impede os três enunciados finais

1. Completar a tabela de transições da configuração física comum. Casos prioritários são `.var (i+1)` com repetição paga da consulta de cauda e `.retArgs/.call` com instalação efetiva do ambiente, modo e PC de entrada no corpo. Depois, provar empilhamento e restauração dos demais frames, formação de argumentos, despachos de pares, alocação, escolhas e retorno global no mesmo invariante. A prova atual de chamada especifica o PC e a retirada do registro, com a configuração fonte explicitada. Ela ainda precisa instalar os campos vivos do próximo estado físico.
2. Construir o percurso de cor após o bit de sucesso, mantendo referências à cauda e aos bits da cor. Ligar o fim da escrita a `Turing.haltList` na mesma máquina que carrega a entrada e executa o solucionador com distinção de falha operacional.
3. Instanciar a composição tarifada dos três trechos no controlador que atender aos dois itens e só então aplicar a cota polinomial ao traço integral em função do $T$ já certificado.

A escolha de interface é a palavra pós-fixa da expansão booleana. A prova de comprimento mostra equivalência polinomial das medidas em relação à palavra antiga. Uma transcodificação física a partir da entrada originalmente prefixada permanece em aberto caso se exija aceitar aquele formato diretamente. Essa decisão preserva as instâncias e as respostas. O refinamento do programa usa os traços booleanos existentes, onde divisão e resto da fonte já foram eliminados do núcleo alcançável.

## Preservação e verificação

A base oficial foi extraída byte a byte e conferida contra seu manifesto. Os 895 registros abrangem os arquivos e auditorias das rodadas anteriores. A cópia pública usada na compilação tem commit `9018388031c8be726195937ab9dfe7c0681d4da1`. A conferência local repetiu 632 hashes desse projeto e verificou todas as revisões Lake. Lean 4.19.0, commit `6caaee842e94`, e Lake 5.0.0 foram executados no ambiente Windows isolado. Mathlib permaneceu em `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

O log limpo documenta a compilação desde uma pasta nova para a extensão. As dependências compiladas do projeto e a cache histórica auditada foram reaproveitadas. Os registros incrementais também são preservados. A primeira tentativa de auditoria sinalizou entradas internas auxiliares geradas pelo compilador na derivação de tipos finitos. O coletor passou a registrar essas entradas e continuou recusando dependências fora da lista padrão na saída de `#print axioms`. Um teste local de resposta não vazia inicialmente esgotou o combustível de mil passos do avaliador de teste. Com dez mil, o teste passou e verificou o bit de sucesso. A cota universal é dada separadamente pelos teoremas.

A execução de ponta a ponta do solucionador binário ainda carece de definição e prova. Os testes executáveis da extensão exercitam apenas os trechos certificados. Os enunciados RAM estão no log de auditoria e os nomes exatos e lacunas no mapa. As instruções para repetição da verificação estão em [REPRODUCAO.md](REPRODUCAO.md).

Os resultados de D2 e os artigos históricos foram preservados. A investigação da rodada foi local.

## Resultados da reprodução entregue

Foram compilados 12 módulos, incluindo o módulo de auditoria. Os 24 comandos finais terminaram com código zero. O tempo total foi de 147.1 segundos. A auditoria consultou 413 declarações da extensão e os três teoremas RAM. Todas as dependências axiomáticas reportadas pertencem à lista `propext`, `Classical.choice` e `Quot.sound`.

[Comandos e códigos de saída](logs/clean_20261220_130424/commands.json) · [Resumo de reprodução e dependências](logs/clean_20261220_130424/summary.json) · [Relatório de axiomas](AXIOM_REPORT.md)
