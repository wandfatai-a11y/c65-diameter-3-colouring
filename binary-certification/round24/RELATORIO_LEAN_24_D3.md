# Rodada Lean 24 — certificação binária de C65

**A certificação binária integral permanece aberta para C65, C65-G e C65 via identidade.** Nesta rodada, uma máquina finita passou a executar a partir da entrada serializada, construir o heap e ler a raiz no mesmo controlador. Também foi demonstrada a relação entre a expansão booleana dos três programas e a tarifa RAM efetivamente certificada. Faltam o despacho completo e a transferência do resultado do heap final até a saída na mesma máquina.

## Base oficial

O ZIP oficial `PNP_Lean_23_D3.zip`, SHA-256 `e040028a2f0329dcf1a87c77cba4442ff78161b5b7f5eb947d9d2eb2611a9b44`, foi conferido entrada por entrada e extraído em `base23`. Os 760 hashes do manifesto da rodada 23 correspondem às entradas do ZIP. Os 632 arquivos da versão pública foram igualmente conferidos na cópia usada para compilar. O commit fixado é `9018388031c8be726195937ab9dfe7c0681d4da1`. Artigos, material histórico, resultados negativos e fila permanente estão preservados na base.

O ambiente usado foi Lean 4.19.0 para Windows x64 e Mathlib do commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, com as nove revisões do lockfile verificadas. Os objetos do projeto público e das dependências vieram do cache da reprodução limpa da rodada 23. As duas extensões são reproduzidas em cache separado. O código novo está em `extension`.

O arquivo histórico da rodada 22, preservado dentro de `base23`, passou novamente na conferência de seus 5.679 hashes e no teste de integridade do ZIP.

## Resultados operacionais

- **Entrada.** `Loader.load_value` começa em `Turing.initList` com a palavra pós-fixa de um valor. Ela contém os bits dos átomos e símbolos para nil e pares. As referências são geradas durante a execução. A máquina produz o heap de `initialize15` e a referência à raiz, além da relação `InputBuild15`, em até $220(L+1)^2$ passos FinTM2. A codificação pós-fixa tem o mesmo comprimento que `valueBits` por `Loader.wire_length`.
- **Primeira consulta.** `Control.load_read_root_quadratic` combina carregamento, transferência das pilhas, retirada do delimitador da referência e leitura da raiz em uma FinTM2 de seis pilhas Bool. O limite é $1234(L+1)^2$. A execução preserva o heap codificado e retorna ausência de célula quando a raiz é nula. Ela para no resultado dessa consulta.
- **Aritmética.** A unidade A provou igualdade, ordem estrita, ordem não estrita, subtração truncada e multiplicação como execuções FinTM2. O somador FinTM2 da rodada 23 cobre a adição. A palavra do produto pode conter zeros superiores e a normalização tem execução separada. Divisão e resto continuam abertos na rota direta. A expansão booleana provada evita esses operadores escalares, desde que se complete a execução finita do programa expandido.
- **Saída.** `Emit.emit_answer` executa em uma FinTM2 de três pilhas Bool, com até $3v+5$ passos para uma lista de $v$ cores. `emit_reconstructed_ordinary` e `emit_reconstructed_gain` vinculam a palavra escrita à resposta materializada dos artigos. A fita de entrada do emissor tem a resposta em `valueBits`. O heap final ainda precisa fornecer essa fita por uma execução efetiva de leitura.
- **Composição e preço.** A expansão das três execuções de ponteiros agora tem limite expresso em função do custo RAM efetivo $T$ do artigo. `fintm2_paid_composition` compõe os traços de entrada, despacho e saída de uma mesma máquina. `finite_global_budget` agrega os custos no nível global. `bounded_micro_trace` justifica a contagem de comandos individuais a partir dos passos agrupados da FinTM2 de programa fixo.

Os testes cobrem soma já preservada e, nesta rodada, comparações, subtração, multiplicação, alocação com leitura de volta, carregamento de árvore aninhada, raiz nula e emissão de rejeição, sucesso vazio e lista de cores. As provas universais de cada componente e as condições de suas interfaces constam dos fontes. A contagem declarada da máquina completa depende de uma prova que ainda falta.

## Ponto exato de integração restante

Construir a tabela fechada do despachante e provar, para toda configuração de fronteira alcançável, um trecho de execução da mesma FinTM2 que realize a transição correspondente. Na rota expandida, os átomos são booleanos e os casos de aritmética escalar são excluídos por invariante. A tabela ainda deve tratar busca no ambiente, construção de argumentos, desvios, lookup de procedimentos, frames, retorno e restauração de pilhas. A prova deve começar depois do carregamento com o modo inicial correto e terminar seguindo as referências da lista de resposta até a fita de saída.

Uma única consulta após o carregamento não cobre o laço. A prova do emissor a partir de uma palavra materializada não cobre a extração do heap. E a comparação com $T$ é uma prova para a máquina de ponteiros intermediária. Por essas razões, L14, G05 e G06 continuam abertos no aspecto binário. Os graus e a medida residual RAM dos artigos permanecem preservados. A correspondência com L01, G01 e G02 está em `CORRESPONDENCIA_LEMAS_ARTIGO.md`.

## Reprodução

Use uma cópia de trabalho compilada da árvore `base23/public` com o lockfile original. A primeira reprodução das extensões exige um diretório de cache vazio exterior ao pacote. O script verifica os hashes da base e do projeto público antes de compilar.

```powershell
python -B reproduce.py --project CAMINHO_DO_PROJETO_PUBLICO_COMPILADO --cache CAMINHO_DE_CACHE_NOVO
```

`--bin` indica o diretório de executáveis da instalação isolada. `--stage base` e `--stage new` permitem reproduzir as duas extensões em comandos separados, usando o mesmo cache. Os logs contêm os comandos, os códigos de saída, os avisos e o tempo de cada etapa. `Round24Audit.lean` imprime os enunciados centrais e consulta os axiomas dos novos teoremas e equações.

A execução começou com cache vazio para as duas extensões. Na primeira passagem da rodada 24, o processo Windows de `Round24CostApplications` encerrou com código 3221225477, sem diagnóstico de falha de elaboração. A retomada preservou os artefatos dos módulos já compilados e repetiu o comando para o mesmo fonte Lean. A repetição retornou 0. A tentativa e a retomada estão em `logs/replay_20261220T153340220848Z` e `logs/replay_20261220T153738466327Z`.

A rodada 23 recompilou 27 módulos com 1.583 consultas individuais de axiomas. A rodada 24 recompilou os **17 módulos novos** com **625 consultas individuais distintas** e **24 testes executáveis**. As consultas finais registraram somente subconjuntos dos três axiomas padrão `propext`, `Classical.choice` e `Quot.sound`. A auditoria por união confirmou as dependências das 6.567 declarações públicas e repetiu as consultas individuais dos três teoremas publicados.

O acervo público foi somente lido. GitHub, artigos publicados, releases e Zenodo permanecem como antes da rodada.
