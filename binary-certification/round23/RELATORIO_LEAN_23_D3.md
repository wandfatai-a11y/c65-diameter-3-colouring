# Rodada Lean 23 — certificação binária de C65

**A certificação binária integral dos três resultados permanece aberta.** A rodada verificou fragmentos FinTM2 binários, a codificação do controle e limites para as configurações alcançáveis, além de preparar a composição com as três execuções publicadas. Continua faltando uma execução ponta a ponta do mesmo controlador binário, da entrada serializada até a saída escrita.

## Base e preservação

A pasta `public` contém os bytes rastreados do commit `9018388031c8be726195937ab9dfe7c0681d4da1` de `wandfatai-a11y/c65-diameter-3-colouring`, obtidos sem editar a origem. O manifesto público conferiu 632 entradas sem divergências, extras ou faltas. O acervo da rodada 22 e a fila permanente estão em `historico`. As adições da rodada 23 estão em `extension`, com o mesmo namespace público. A compilação usa Lean 4.19.0, revisão `6caaee842e94`, e Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, com os nove checkouts fixados no `lake-manifest.json` público. A reprodução Windows reaproveita o cache das dependências oficiais.

A cópia do ZIP histórico tem o mesmo SHA-256 do arquivo de origem. A conferência também recalculou os 5.679 hashes do manifesto raiz desse ZIP, com zero divergências. O arquivo `PROVENIENCIA.json` registra a verificação dos 29 módulos históricos reaproveitados na extensão. Seus corpos coincidem após normalizar o namespace e os imports, incluindo os módulos agrupados em seções no catálogo.

| Teorema público | Grau RAM no número de vértices | Certificado binário integral |
|---|---:|---|
| `SmallDiameterColoring.D3C65.c65_time_bound` | 10.320 | Aberto |
| `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` | 5.220 | Aberto |
| `SmallDiameterColoring.D3C65.c65_identity_time_bound22` | 5.220 | Aberto |

Os três teoremas públicos preservam correção, completude, determinismo e reconstrução sob suas respectivas promessas de entrada e diâmetro. Na especialização por identidade, o grau mais baixo pertence ao algoritmo via C65-G. O coeficiente publicado no expoente do peso da medida residual após fecho é 128.849.018.880 nos três casos.

## Resultados desta rodada

1. **Redução do problema ao controlador de ponteiros.** Os programas permanecem fixos. A ponte usa `Runs` para a tarifa e `dataStep` para a execução independente do observador. Cada transição tarifada positiva contribui à soma global. Uma execução terminada fornece combustível suficiente ao observador executável `runFuel`. Ele executa transições RAM, que por si podem fazer leituras, alocações e operações sobre números.
2. **Representação e memória.** `configWord_unique` prova que uma palavra de configuração determina univocamente o estado RAM que representa. `prefix_config_word` limita o tamanho do código de controle, do heap compartilhado e da pilha em cada prefixo tarifado. Os módulos de memória refinam leitura e alocação append-only a execuções FinTM2 sobre símbolos Bool. A extração de cada campo de um par tem traço FinTM2 para o payload já desmarcado. A codificação mista usa átomos binários e referências unárias de tamanho limitado pelo heap.
3. **Aritmética.** O catálogo sobre palavras expande as oito primitivas aritméticas em expressões que operam sobre palavras e listas. Os programas ordinário, generalizado e especializado têm checagens próprias dos rótulos usados pela expansão. O somador independente tem realização FinTM2, com até (2(|a|+|b|)+3) transições e no máximo seis ações de pilha por transição. O catálogo dos oito operadores está na linguagem intermediária. A realização FinTM2 do somador não se estende por esse fato aos outros sete.
4. **Entrada e saída.** `read_binary_wire` usa uma máquina finita de pilhas para consumir uma entrada auto-delimitada e entregar a palavra validada em outra pilha. `InputBuild15` já paga a construção no heap RAM a partir de um valor semântico. A rodada prova a relação entre essa tarifa e o espaço ocupado. O leitor `readAnswer` segue a lista já reconstruída e produz um bit de status e dois bits por cor, com limite (2v+1) para (v) vértices. Ele ainda chama a operação de leitura de heap em nível RAM.
5. **Auditoria de fidelidade.** Uma sequência de pares com dois ponteiros para o mesmo filho tem tamanho polinomial como heap e representação em árvore exponencial. A interface geral deve conservar o compartilhamento. Para as três saídas C65, o leitor específico percorre as cores materializadas, sem expandir subestruturas arbitrárias. A diferença entre estado final e falha de passo também está documentada.

Na fronteira operacional, `allocated_dispatch_binary` liga o heap atualizado e o endereço retornado de cinco casos de `dataStep` à saída do alocador finito. `projected_dispatch_binary` identifica as duas execuções FinTM2 das projeções, com a transferência do payload entre elas ainda aberta.

`MixedConfigWord` oferece um formato único de trabalho para essa transferência. Átomos do heap ficam em binário, referências e campos do controle usam palavras unárias delimitadas sobre símbolos Bool, e os índices das tabelas estáticas permanecem limitados em função do programa fixo. O limite quadrático da palavra de configuração cobre as referências unárias. Ele permite usar diretamente o formato de endereço exigido pela leitura e pela alocação.

Os três enunciados `c65_paid_bit_pointer`, `c65g_paid_bit_pointer` e `c65_identity_paid_bit_pointer` dão uma segunda fronteira concreta. Nela os programas expandidos têm átomos booleanos, execução de ponteiros paga e resultado representado bit a bit. A potência 60 demonstrada nessa fronteira é sobre o comprimento do fluxo e o custo do `Eval` expandido, para largura de código fixa. A quantidade cobrada ainda é da máquina de ponteiros intermediária.

## Como compor uma futura simulação

Suponha que uma única máquina convencional realize os passos das execuções alcançáveis com uma margem polinomial comum. O lema `priced_run_simulation_prefix` soma as execuções locais no mesmo orçamento. Se uma etapa de tarifa $c_i$ usa até $A(T+L+1)^k c_i$ transições elementares, a passagem pelo programa inteiro usa no máximo $A(T+L+1)^{k+1}$, pois a soma de $c_i$ é no máximo $T$. O carregamento da fita e a emissão de resposta precisam ser acrescentados com majorantes próprios.

`compose_bit_cost` prova que se a simulação completa satisfizer $B\le A(T+L+1)^c$, uma cota de $L$ de grau $d$ em vértices e uma cota RAM de grau $a$ se compõem num grau externo $c\max(a,d)$ e em coeficiente $128849018880c$ no expoente subexponencial. O valor de $c$ depende da prova de execução binária.

Para o fluxo `valueBits` já documentado no código público, `graph_input_bits_canonical20` limita o comprimento a $60(v+5)^3$ para o ordinário e para a entrada ordinária do algoritmo via identidade. `input_bits_canonical21` dá $300(v+10)^3$ para Gain. Por isso, se a máquina completa usar esse fluxo, os graus externos condicionais são $10320c$ para o ordinário original e $5220c$ para os outros dois. Nenhum deles é um grau binário numérico certificado nesta rodada.

## Próxima obrigação concreta

Fechar **um** controlador FinTM2 ou multitape equivalente para os programas fixos. O invariante deve ligar a codificação dos identificadores de instrução e os frames aos formatos usados pelos fragmentos de memória e aritmética. Em seguida, a obrigação local é cobrir cada caso bem-sucedido de `dataStep`, restaurar as pilhas de trabalho e provar a tarifa em transições. A composição precisa partir da fita inicial e terminar com a saída serializada. A partição de trabalho evita reimplementar centenas de módulos de coloração.

`MAPA_CERTIFICACAO_BINARIA.md` localiza os componentes e os obstáculos. `AUDITORIA_MODELO_COMPUTACIONAL.md` registra o exame das tarifas e o contraexemplo de expansão. `CORRESPONDENCIA_LEMAS_ARTIGO.md` separa a lacuna binária de L14, G05 e G06 dos limites editoriais ou de generalidade em L01, G01 e G02.

## Reprodução

O `lake build` público começou sem cache de fontes próprios, com o cache de dependências já disponível, e terminou com código 0 em 44 min 03,928 s. O log integral está em `logs/PUBLIC_BUILD.log`, incluindo os avisos de linter e de limiar de avaliação de potências. Durante a pausa perto do fim, uma retomada em cópia auxiliar foi preparada e interrompida depois que a compilação original voltou a avançar. Os fontes públicos permaneceram intactos.

A extensão compilou os 27 módulos em diretório temporário novo, todos com código de saída 0. A auditoria individual registrou 1.583 declarações da extensão. A execução pública verificou a presença dos 6.567 nomes no ambiente e a união dos axiomas transitivos. As consultas individuais aos três teoremas públicos e as individuais da extensão registraram apenas o subconjunto aplicável de `propext`, `Classical.choice` e `Quot.sound`. Os comandos e os resultados constam de `AXIOM_REPORT.md` e de `logs`.

Em uma nova extração, com Lean e Lake 4.19.0 disponíveis, o comando abaixo confere a integridade da cópia pública, executa os alvos públicos, consulta seus enunciados e axiomas, e compila as extensões em cache novo. A auditoria pública padrão confirma todos os 6.567 nomes e a união de suas dependências, com consultas individuais para os três teoremas principais. Use `--individual-public-axioms` para repetir também todas as consultas individuais congeladas. Use `--bin` para indicar uma instalação existente fora do PATH e `--packages` para usar uma cópia de dependências já fixadas. Sem esse cache, o Lake obtém as dependências do lockfile pelos canais configurados. A execução não usa credenciais nem exige mudar configurações globais.

```powershell
python -B reproduce.py --require-clean
```

O script registra os comandos, saídas integrais, tempos e códigos de saída em `logs`. Os testes executáveis exercitam soma com transporte e zero, parada do somador, alocação e leitura de volta, leitura do endereço nulo e quatro formatos de resposta. Os casos de saída incluem instância insatisfatível, instância vazia satisfatível, cor válida e representação malformada. Os testes verificam os fragmentos em que se apoiam as novas provas.

As provas e artigos do pacote original ficam separados da extensão. Não houve atualização do GitHub, de releases, de artigos públicos ou do Zenodo.
