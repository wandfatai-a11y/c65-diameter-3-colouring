# Recuperação física da resposta no controlador 26

A rotina `SmallDiameterColoring.SIM26.emitAnswer` recebe a referência da resposta já calculada pelo programa comum, no banco 5. Ela consulta o heap diretamente por `heapRead`. Nenhuma lista de cores é fornecida ao emissor como entrada auxiliar.

O valor expandido de rejeição é o par de duas referências nulas e produz o bit falso no banco 1. O valor de sucesso tem etiqueta um e carga contendo a lista expandida e o marcador vazio. A lista é percorrida a partir do banco 54. Cada nó não vazio é lido uma vez como nó de lista e uma vez pela referência à carga; a referência à cauda fica disponível para a iteração seguinte antes de ler a cor. O valor de cor é uma natural expandida, cujo conteúdo referencia a lista de bits menos significativos primeiro. Para os valores canônicos 0, 1 e 2 a rotina escreve, respectivamente, 00, 10 ou 01. O marcador de fim de lista encerra a iteração. Um sucesso vazio escreve apenas o bit verdadeiro.

| Bancos | Papel |
|---|---|
| 1, 5, 8 | Saída pública, entrada com a referência da resposta e sinal de falha de decodificação |
| 48 | Acumulador de saída em ordem inversa, consumido para produzir a fita final |
| 49–52 | Tipo, campos e carga lidos do heap |
| 54–56 | Cursor de lista, condição do laço e referência à cor |
| 57–58, 60–61 | Campos temporários, cauda de palavra e referência preservada entre leituras |

A escrita do bit de presença e dos pares de bits usa instruções explícitas. O movimento final retira um bit por vez do acumulador reverso. Leituras de heap preservam suas células pela interface comum. Tags inválidas e palavras que não codificam cores resultam no sinal do banco 8. A limpeza geral dos bancos e a distinção terminal entre rejeição e falha pertencem ao controlador externo à rotina, para que o término de sucesso possa ser formulado com `Turing.haltList`.

As obrigações universais desta rotina são um invariante de laço sobre a referência à cauda representada e a saída acumulada, a correspondência proveitosa de cada etiqueta com a forma de `binaryTree` e o custo total da travessia. O caminho legal executa um número fixo de leituras por cor e produz dois bits por cor. Uma cota formal em passos FinTM2 depende ainda das provas de custo do macro `heapRead` e dos movimentos de cópia, teste e reversão na mesma máquina.

## Testes executados

`Round26OutputTests.lean` inicializa as pilhas com uma codificação de heap calculada separadamente a partir dos valores de referência. Para cada caso, o harness executa `Turing.FinTM2.step` em um controlador construído com exatamente a mesma rotina `emitAnswer` usada pelo programa integral. Também executa a tabela correspondente e compara saída, falha e número de transições. A última instrução `halt` conta em FinTM2, enquanto o avaliador de tabela a usa como condição de parada.

| Caso | Passos FinTM2 | Resultado |
|---|---:|---|
| Rejeição | 82 | `0` |
| Sucesso vazio | 1.121 | `1` |
| Cores 2, 0, 1, 2 | 98.556 | `101001001` |
| Cor ilegal 3 | 7.842 | Falha sinalizada e saída vazia |
| Etiqueta inválida | 216 | Falha sinalizada e saída vazia |

O último comando do teste retornou 0. A primeira tentativa detectou a diferença de uma transição na convenção de parada. Durante a segunda tentativa, o caso de várias cores esgotou o limite experimental de 200.000 passos; o ensaio final usou combustível de dois milhões para a tabela e o tempo observado mais dois para repetir em FinTM2. A primeira versão copiava a fita do heap inteira em cada consulta. A versão final restaura somente o prefixo percorrido e foi executada de novo. Os logs das tentativas estão preservados. Esses ensaios verificam o procedimento físico de emissão e usam heaps preparados especificamente para o teste.


`wireHeap_length_le` prova o limite $h(2h+4)$ para o comprimento da fita física quando há $h$ células, sob os invariantes anteriores de átomos booleanos e endereços válidos. Esse limite é uma cota de representação. A verificação do número de passos do leitor de prefixo para todos os estados válidos permanece aberta.
