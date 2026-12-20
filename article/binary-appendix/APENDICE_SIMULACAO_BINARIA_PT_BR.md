# Apêndice de simulação binária do C65

**Teorema.** Os traços RAM certificados para C65 ordinário, C65-G e coloração ordinária por especialização identidade admitem simulação por máquinas de Turing multifita determinísticas. Nas hipóteses de entrada dos respectivos teoremas, se $T$ é a tarifa total certificada e $L$ o comprimento da entrada binária abaixo, o custo total satisfaz $B\le A(T+L+1)^3$, para uma constante absoluta comum aos três programas fixos. A máquina decide e escreve exatamente a coloração reconstruída pelo respectivo programa. Esta é uma prova matemática convencional. A certificação binária integral em Lean, inclusive a do controlador da rodada 26, permanece aberta.

## 1. Entrada e inicialização

Seja $\beta(a)$ a expansão binária mínima de $a$, do bit menos significativo ao mais significativo, vazia para zero. A palavra de um átomo é `01`, seguida de um marcador `1` antes de cada bit de $\beta(a)$ e de um `0` para encerrar. Nil é `00`. Um par é `1` seguido dos códigos dos filhos esquerdo e direito. Uma lista é uma espinha de pares terminada em nil. Cada linha $(a,b)$ das listas de dados é um par de átomos.

A entrada ordinária, usada também pela identidade, tem a ordem `[edgesVal G, stateVal s, nat v]`. Em Gain, a ordem é `[nat v, stateVal s.domains, pairsVal s.tables]`. As arestas guardam os dois vértices, os domínios guardam pares vértice-cor e uma proibição generalizada guarda dois índices de átomos da forma $3u+a$. A codificação mantém ordem, repetições, laços de tabela e chaves inertes permitidas. Para os dois casos ordinários, as listas têm no máximo $v^2$ e $3v$ linhas, além da simetria, irreflexividade e promessa de diâmetro do grafo. Em Gain há até $3v$ itens de domínio, $9v^2$ linhas de tabela, chaves até $3v+3$, simetria por transposição nas chaves válidas e diâmetro até três na sombra forte. O leitor verifica a sintaxe binária. Ele preserva as listas físicas e usa essas propriedades sem precisar testar diâmetro ou canonicalidade extensional.

Com $r_1,r_2$ linhas armazenadas e $b(a)=|\beta(a)|$, temos
$$
L=12+2b(v)+8(r_1+r_2)+2\sum_{\mathrm{linhas}\ (a,b)}(b(a)+b(b)).
$$
As hipóteses de tamanho implicam $L=O((v+1)^2\log_2(v+2))$. Para $v\in\{0,1\}$, vale trivialmente $v\le L+1$. Para $v\ge2$, a promessa de diâmetro garante uma caminhada entre quaisquer dois vértices do grafo relevante, que é, portanto, conexo. Uma árvore geradora contém $v-1$ arestas distintas. No caso ordinário, cada aresta é testemunhada por uma linha armazenada. Na sombra forte de Gain, cada aresta de $u$ a $w$ tem uma permutação testemunha $g$ com $(a,g(a))$ proibido para toda cor $a$. Com $a=0$, obtemos a linha armazenada $(3u,3w+g(0))$ por `decode_table19`. Como uma linha determina seus dois extremos, cada uma testemunha no máximo uma aresta não orientada. As arestas da árvore geradora requerem ao menos $v-1$ linhas distintas. Cada linha contém pelo menos um bit, logo $v-1\le L$ e $v\le L+1$. A comparação dispensa preenchimento artificial.

O parser mantém uma pilha de pares incompletos. Ao reconhecer um par, cria um marcador de filho esquerdo por preencher. Quando obtém o endereço do filho esquerdo, grava-o no marcador e analisa o filho direito. Quando obtém o direito, aloca o par e comunica seu endereço à continuação. Um átomo é alocado e nil retorna zero sem alocação. A primeira célula tem endereço um e cada nova célula é anexada ao fim. Por indução na gramática, a alocação é exatamente a de `initialize15`, da esquerda para a direita em pós-ordem. O modo inicial recebe o endereço da raiz, o código de entrada fixo e pilha vazia. Há $O(L+1)$ eventos de análise. Com no máximo $L$ células e $L$ frames e palavras de no máximo $O(L+1)$ bits, cada evento pode custar até $O((L+1)^2)$ usando varreduras completas. A inicialização cabe em $O((L+1)^3)$.

## 2. Configurações e limites de todos os prefixos

Use um número fixo de fitas. O heap armazena, em ordem de alocação, registros com tag de átomo ou par e campos binários delimitados. A referência é a posição do registro e zero é nulo. O par armazena duas referências, conservando o compartilhamento. O modo e a pilha contêm tags, referências e identificadores de código de largura fixa. As expressões, caudas estáticas de listas de argumentos e rótulos pertencem ao programa fixo. A consulta por rótulo mantém a primeira ocorrência. A máquina pode usar marcadores de trabalho de alfabeto finito. Codificando cada símbolo de trabalho por um bloco binário de largura constante, uma transição de trabalho vira um número constante de transições binárias. A entrada e a saída usam fitas de bits sem esses blocos.

Se $I$ é a tarifa de inicialização e $t$ a tarifa de um prefixo, `bits` do heap é no máximo $1+I+t$. A inicialização começa com tamanho um e cada alocação que acrescenta uma célula cobra ao menos o tamanho dessa célula. A mesma regra vale para toda alocação subsequente. Os lemas Lean `input_build_heap_bits` e `priced_run_heap_bits` confirmam essas cotas. `saveCost` contém o tamanho do modo e de toda a pilha do sucessor. Na configuração inicial, a pilha está vazia e a referência raiz cabe no heap já construído. A fita em cada fronteira usa, portanto, $O(I+t+L+1)$ símbolos. Com $S=T+L+1$, o limite é $O(S)$ em todos os prefixos certificados. A máquina não precisa conhecer $T$.

## 3. Instruções físicas e fidelidade ao passo

Para ler o heap, percorra os registros em ordem, compare a referência com um contador binário e copie os campos ao encontrar a posição pedida. Zero e uma posição fora do heap devolvem ausência. O contador vive em outra fita, e a fita do heap só retorna à origem ao terminar a consulta. Há $O(S)$ registros com comparação, incremento, cópia e reposicionamento de cabeças de até $O(S)$ por registro. A leitura custa $O(S^2)$. Alocar é anexar um registro e devolver a próxima posição, ao mesmo custo máximo. Empilhar, substituir ou remover um registro de continuação com um número fixo de campos custa $O(S)$, inclusive uma cópia integral da cauda. Uma variável de índice $i$ faz $i+1$ leituras de pares do ambiente, seguindo a cauda $i$ vezes. O maior índice pertence ao código fixo.

Comparações usam comprimentos e uma varredura desde o bit alto quando houver empate. A adição percorre os bits com transporte e a subtração compara primeiro e trunca em zero quando o minuendo é menor. Com operandos de até $w$ bits, a multiplicação por deslocamento e soma mantém uma palavra deslocada e a soma parcial de até $2w+O(1)$ bits. Há no máximo $w$ rodadas, cada uma com varreduras e reinicializações de cabeças de $O(w)$. Na divisão longa por $d>0$, dado o resto $r<d$ do prefixo, o próximo bit $b$ produz $z=2r+b$. Escolhe-se bit um de quociente e resto $z-d$ se $z\ge d$, ou bit zero e resto $z$ se $z<d$. O invariante de quociente e resto vale porque $z<2d$. Assim há uma única comparação e, no máximo, uma subtração por bit. Para divisor zero, o quociente é zero e o resto é o dividendo, conforme Lean. Toda aritmética custa até $O(w^2)$ e usa palavras de $O(w)$ bits. Como $w=O(S)$, o custo é quadrático em $S$.

A tabela abaixo cobre os quatro modos da fonte. Os retornos impróprios, as células de tipo incorreto e os rótulos ausentes são falhas operacionais.

| Modo | Ações da máquina |
|---|---|
| `eval` | Variável consulta o ambiente, literal aloca átomo e nil retorna zero. Pares e operações binárias guardam o operando direito e avaliam o esquerdo. Projeções e `isnil` guardam sua tag. `ite` guarda os dois ramos, `letE` guarda corpo e ambiente, e uma chamada guarda o rótulo e entra em `args`. |
| `args` | Lista vazia retorna zero em `retArgs`. Lista não vazia guarda cauda e ambiente em `argsHead` e avalia a cabeça. |
| `retArgs` | Em `argsTail`, aloca o par de cabeça e cauda. Em `call`, consulta o primeiro corpo com o rótulo e avalia com o ambiente de argumentos. As demais alternativas falham. |
| `ret` | `pairLeft` e `binLeft` salvam o primeiro resultado e restauram o contexto do segundo. `pairRight` aloca o par e `binRight` lê dois átomos e aloca o valor da operação. `fst` e `snd` exigem par. `isnil` testa referência zero. `ite` exige átomo e testa valor zero. `letE` aloca a extensão do ambiente. `argsHead` guarda o resultado em `argsTail` e retoma os argumentos. A pilha vazia devolve a raiz à saída. |

Cada caso reproduz o sucessor de `rawStep`. `step` acrescenta a tarifa de salvamento e conserva o sucessor, como confirma `dataStep_exact`. A tarifa é usada na prova e não no controle da máquina. Há um número constante de operações por passo, salvo as consultas de variáveis delimitadas pelo código fixo. O custo é, portanto, $O(S^2)$ por passo, inclusive cópias, alocações, restauração de cabeças e aritmética. Um traço certificado alcança `ret` com pilha vazia e não uma falha operacional.

## 4. Resposta e composição

`answerVal20` e `answerVal21` dão nil quando não há solução. No sucesso, dão um par com uma lista de átomos de cor na primeira posição e nil na segunda. A identidade termina em `answerVal21 (solve22 G s)`. A reconstrução já consta do endpoint certificado. Com raiz zero a fita recebe `0`. Com raiz positiva, leia o invólucro, escreva `1`, e siga exatamente $v$ conses da lista lendo um átomo de cor por cons. Para a cor $a$, escreva $[a=1,a=2]$. O sufixo representado pelo ponteiro a cada iteração é o sufixo da coloração certificada em ordem de vértices originais. A saída bem-sucedida de uma instância vazia é `1` e usa um invólucro alocado. Assim a fita distingue rejeição de solução vazia. A leitura não expande o DAG, pois visita só o invólucro, a espinha e as cores. São até $2v+1$ consultas e $2v+1$ bits escritos, com custo $O((v+1)S^2)$.

Como a tarifa de cada passo bem-sucedido é pelo menos um, há no máximo $T$ passos. A soma do custo de inicialização, do custo dos passos e do custo da saída é limitada por uma constante vezes
$$
(L+1)^3+(T+1)S^2+(v+1)S^2,
$$
que é $O(S^3)$ porque $v\le L+1$. A constante depende apenas dos três programas fixos e das rotinas de fita. O overhead é aplicado uma única vez ao traço global.

## 5. Transferência das três cotas

Seja $\Psi(N)=\sqrt{N\log_2(N+2)}$. No ordinário, $N$ é a medida de `saturate`. No Gain, é a cardinalidade dos ternários após `close`. A igualdade `transformed_measure22` garante a mesma medida após a propagação inicial no caso identidade. Como $L+1=O((v+100)^3)$, o termo acrescentado à tarifa é absorvido na cota RAM antes de elevar ao cubo. A relação $v\le L+1$ transporta o mesmo grau para o tamanho codificado.

| Lema | Algoritmo | Grau RAM | Grau binário suficiente em $v+100$ ou $L+1$ | Coeficiente de $\Psi(N)$ |
|---|---|---:|---:|---:|
| L14 | C65 ordinário | 10.320 | 30.960 | 386.547.056.640 |
| G05 | C65-G | 5.220 | 15.660 | 386.547.056.640 |
| G06 | Ordinário pela identidade | 5.220 | 15.660 | 386.547.056.640 |

| Escopo | Resultado |
|---|---|
| Lean anterior | Três cotas RAM, correção, reconstrução e infraestrutura de prefixos e ponteiros. |
| Prova matemática nova | Simulador multifita binário com custo cúbico no orçamento global, sob as promessas originais. |
| Lean em aberto | Traço integral em uma FinTM2 e prova global de correção e custo para o controlador concreto. |
| Obrigações matemáticas abertas neste escopo | Nenhuma identificada para a transferência convencional nos três teoremas. O reconhecimento das promessas seria outro enunciado. |

