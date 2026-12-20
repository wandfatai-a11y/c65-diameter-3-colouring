# Testes da rodada 26

A matriz tem 12 entradas, quatro por programa. Cada programa recebe uma instância vazia, uma aresta inviável com a mesma cor forçada nos dois vértices, uma aresta com propagação de singleton e uma instância triangular com três cores. A especialização por identidade percorre a transformação de arestas em tabelas. A amostra de instâncias pequenas não alcança a contração B4 nem as fases estruturais. Uma alegação empírica sobre reconstrução por contração exigiria outro teste.

A palavra de instância em `expected.tsv` é a codificação pós-fixa expandida. Seu prefixo para a máquina comum é 00 para C65 ordinário, 01 para C65-G e 10 para a especialização. As palavras esperadas foram calculadas pelo avaliador direto das expressões e catálogos originais em `Round26Fixtures.lean`. O avaliador é um oráculo de comparação restrito ao teste e fica fora do código da máquina. O avaliador de ponteiros `sourceRun` permite uma segunda comparação com `dataStep`.

A contagem de `replay_rom.cjs` registra as transições da tabela até encontrar a célula de parada, em conformidade com `tableStep`. Para a transição FinTM2 que executa essa instrução de parada e alcança a etiqueta `none`, some um. Os limites de combustível e tempo do processo são informações de teste. Uma saída parcial sem parada e um sinal de falha não contam como teste bem-sucedido.

O arquivo `RunController.lean` permite também testar `executeTable` diretamente no Lean. O reprodutor Node executa a tabela exportada pelo Lean com pilhas booleanas concretas. O caso `.not` da condição troca os destinos, preservando o comportamento das condições em pilhas vazias. A execução Node é um teste independente da tradução, sem substituir a prova de correspondência do laço `tableStep`.

## Resultados já comparados na fonte

`source_pointer_crosscheck.log` registra uma segunda execução de `dataStep` para as seis entradas vazias ou inviáveis. `source_pointer_sat_results.log` registra a segunda execução para as três arestas com propagação. Esses nove casos confirmam as palavras do avaliador direto e exercitam chamadas aninhadas e consultas com índice acima de zero. O caso do triângulo foi avaliado diretamente nas expressões dos três catálogos originais. A tentativa do avaliador por ponteiros de executar os 12 casos em lote encerrou a sessão Windows com código `0xc0000005`; seu log está incluído.

## Reprodução da tabela

Com os módulos da extensão no caminho Lean, compile também `RunController.lean` e execute `ControllerCLI.lean`:

```text
lake env lean --run /caminho/ControllerCLI.lean rom common /caminho/common.rom
python /caminho/run_suite.py /caminho/common.rom /caminho/resultados.tsv --fuel 10000000
python /caminho/compare_fintm2.py /caminho/resultados.tsv
```

O ROM contém rótulos de controle finitos e instruções locais. O script reconhece explicitamente esgotamento de combustível, falha marcada e limite de tempo do processo. Em todos esses casos a comparação completa informa falha.

O reprodutor agrupado identifica ciclos completos de controle com uma única remoção no banco guardado, sem consultar os demais bancos. Em cada ciclo aceito ele grava apenas repetições constantes em outros bancos. O número de iterações agrupadas é limitado a uma sequência de bits iguais e ao combustível restante. Assim o caminho identificado e a contagem permanecem comparáveis ao reprodutor que executa uma transição por vez. Ambos usam a mesma tabela obtida por Lean. Para usar o reprodutor agrupado no script, acrescente `--grouped`.

O primeiro teste independente com o reprodutor simples terminou o caso ordinário vazio após 1.512.258.241 transições da tabela. A palavra foi `1`, sem marcador de falha e com todos os outros bancos vazios. O ROM comum tem 1.473.496 instruções e SHA-256 `2599fde0eb369702c9cb67ea75a4a5356c7ceb3db5c1ed15fac371e32ba8bf42`.

| Caso vazio no controlador comum | Transições até a instrução de parada | Palavra | Pilhas auxiliares |
|---|---:|---|---|
| C65 ordinário | 1.512.258.241 | `1` | Vazias |
| C65-G | 4.869.264.968 | `1` | Vazias |
| Ordinário via identidade | 8.597.928.115 | `1` | Vazias |

Esses três resultados foram computados também pelo reprodutor simples. As tentativas com 100 milhões e 4 bilhões de transições permanecem nos registros, inclusive limites de combustível e de tempo do processo. Cada custo total correspondente à máquina FinTM2 inclui mais um passo para executar a instrução final de parada.

### Reprodução rápida com contagem exata

O reprodutor `replay_grouped.cjs` agrupa apenas sequências cuja rota foi identificada na tabela exportada. Um ciclo reconhecido consulta um único banco antes de consumir exatamente um bit e só empilha dados constantes nos demais bancos. Ele pode ser repetido até o fim do bloco de bits idênticos. Uma cadeia de seleções também pode avançar enquanto o banco guarda bits disponíveis. O reprodutor soma todas as transições agrupadas. O resultado é empírico e o agrupamento não tem prova Lean. As três execuções vazias foram cruzadas com o reprodutor independente de transição unitária, com as mesmas palavras e contagens. `NestedController.lean` também cruza a tabela e o executor Lean verificado em 199.510 passos FinTM2 para um catálogo pequeno.

As tentativas completas registram separadamente parada, combustível esgotado e limite de tempo da execução hospedeira. `AdditionalFixtures.lean` produz mais nove entradas com um domínio unitário, domínio vazio e dois vértices com cores forçadas. Em todos os casos, o esperado vem do código fonte antes da comparação com a ROM.

O cruzamento em [logs/replayer_crosscheck.log](../logs/replayer_crosscheck.log) obteve o mesmo PC, as mesmas fitas observadas e a mesma contagem após cem milhões de transições nos três prefixos de entrada vazia. Para o seletor reservado e uma palavra com operandos ausentes, os dois reprodutores concordaram sobre a parada com falha.
