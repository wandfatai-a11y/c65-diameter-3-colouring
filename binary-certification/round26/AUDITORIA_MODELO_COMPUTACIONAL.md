# Auditoria do modelo computacional

`Round26Machine.finiteMachine` produz sentenças FinTM2 que operam sobre um número fixo de pilhas de bits. As instruções agrupadas têm profundidade máxima 3, e `binary_micro_bound` demonstra até quatro microinstruções por passo agrupado, contando o acesso ao rótulo. As rotinas de alto nível, como copiar, alocar, ler uma célula, consultar variáveis ou escrever a saída, são programas que expandem para essas instruções.

O estágio de compilação gera uma tabela fixa para os três algoritmos. A consulta em tempo de execução é a aplicação de uma tabela finita indexada pelo estado da máquina. Os índices armazenados nas fitas são palavras unárias. Um acesso ao heap calcula o número de células mais novas, percorre a fita e restaura fisicamente o prefixo movido. Os códigos das instruções de fonte são finitos e seus comprimentos são limitados pela ROM. Os endereços de heap e os registros de continuação podem crescer com a instância.

`wireHeap_length_le` dá o comprimento máximo de $h(2h+4)$ para $h$ células booleanas com endereços no intervalo permitido. `heap_read_offset` identifica a célula selecionada pelo deslocamento $h-p$ na fita mais nova primeiro. `billed_wire_heap` relaciona esse comprimento ao preço de um prefixo da fonte. Esses teoremas verificam a representação e seu limite. Ainda cabe demonstrar que a fita efetivamente mantida pelo controlador satisfaz essa relação depois de cada operação.

No roteiro de custos, a leitura de um prefixo, sua restauração, a cópia de uma referência e o empilhamento dos campos são cobrados pelos movimentos reais. Para uma ROM fixa, índices estáticos de variáveis e o número máximo de campos por frame são constantes. A escrita de uma cor legal consulta um número fixo de células e segue a cauda sem expandir o grafo de objetos compartilhados. Para obter a cota global, é preciso demonstrar essas tarifas dentro da execução atual e associar a quantidade de iterações ao traço fonte cobrado. A passagem de uma cota de grau fixo ao expoente do artigo já existe em `absorb_paid_ram`.

## Verificação adversarial

- Uma operação `.bin` seria rejeitada pelo controlador. A exclusão de quatro classes escalares no traço fonte foi formalizada. Ainda falta transportar esse invariante à representação de execução.
- Em programas malformados, uma chamada sem corpo é detectada durante o despacho do opcode compilado, antes de percorrer os argumentos. A fonte detecta a ausência do corpo depois de formar a lista. A simulação deve excluir esse caso nos três catálogos ou alinhar esses diagnósticos.
- A instrumentação de testes com vetores de dependência usa a fonte como comparador depois da execução. Não participa da geração da resposta pelo controlador.
- Um teste com combustível insuficiente detecta apenas que o limite de passos utilizado no teste acabou.
- O passo agrupado de parada conta em FinTM2. O contador do exportador de ROM registra instruções anteriores à parada. Assim, um teste terminado corresponde a essa contagem mais um. A contagem tem prova no executor Lean com PC verificado. O reprodutor Node é um executor experimental independente da exportação.

A preparação da ROM inicialmente encontrou um problema de desempenho na exportação em Windows. A mesma construção passou a capturar o índice antes de estender a tabela. A compilação das expressões também passou a compartilhar linhas estáticas idênticas. O log final exporta 1.473.496 instruções e verifica a igualdade do SHA-256 com `tests/common.rom`. Isso diz respeito à construção fixa da máquina. Os tempos de execução sobre as instâncias são registrados separadamente.

O executor Lean admite o rótulo de guarda adicional da FinTM2 que representa o fallback da tabela. A verificação externa da ROM exportada exigiu que todos os destinos gravados estejam dentro das próprias linhas da ROM. As execuções bem-sucedidas observadas terminaram na instrução de parada da tabela. Esse controle sobre a ROM concreta não demonstra em Lean que o catálogo implementa a semântica fonte.

Para a próxima prova de custo, um contrato suficiente é cobrar até uma constante vezes $(U+L+1)^2$ por passo fonte e por elemento de saída, sob o invariante da fita, e limitar a quantidade dessas fronteiras por uma constante vezes $U+L+1$. O produto seria de grau fixo três, incluindo um parser e uma limpeza final dentro do mesmo envelope. Esse argumento descreve o orçamento a provar. A correspondência dos passos, os limites locais e a contagem das iterações da máquina atual ainda não instanciam esse contrato.
