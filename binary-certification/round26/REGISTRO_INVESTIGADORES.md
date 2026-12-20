# Registro dos investigadores

Trabalharam em paralelo quatro unidades, contando a coordenação. Os três subagentes reais foram `b26`, `c26` e `d26`. A interface fornece o modelo herdado da sessão e não expôs identificadores independentes verificáveis.

| Unidade | Participante | Entrega |
|---|---|---|
| A | Coordenador | DSL executável, ROM fechada, parser, integração de heap, ambientes, chamadas, frames, retorno global e modo de saída. Limitou a profundidade das instruções, ligou a representação física do heap ao preço da fonte e conduziu a compilação e os testes. |
| B | `b26` | Inventário e matriz de 35 casos, exclusão formal dos escalares, equivalência dos passos do executor de testes com FinTM2 e ponte entre `initList` e `haltList` para execuções verificadas. |
| C | `c26` | Heap com endereços estáveis, leitura com restauração da fita, alocação, emissor físico completo, limite do tamanho da fita e testes com solução vazia, rejeição e múltiplas cores. |
| D | `d26` | Vetores de teste e comparadores de fonte, exportação da ROM, execução experimental e auditoria dos custos e limites. |

A reconciliação fixou cedo um conjunto comum de 96 pilhas e as operações de palavras empregadas no heap, nos frames e na saída. A unidade C ajustou a leitura para restaurar apenas o prefixo percorrido. A unidade B verificou a parada com registrador reinicializado. A unidade D compartilhou os casos de regressão e a interpretação dos contadores de passos.
