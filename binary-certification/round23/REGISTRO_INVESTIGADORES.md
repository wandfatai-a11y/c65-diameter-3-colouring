# Registro dos investigadores

Quatro investigadores reais participaram. As unidades A, B e D foram executadas por três subagentes distintos. A unidade C coordenou a reprodução, escreveu a ponte e reconciliou os resultados. As quatro frentes tiveram sobreposição temporal, conforme os logs de compilação e as mensagens de progresso. Nenhum modelo foi selecionado explicitamente para as unidades. O identificador de um modelo diferente por investigador não foi verificado.

| Unidade | Investigador | Contribuição e verificação |
|---|---|---|
| A | `/root/arithmetic23` | Recuperação do catálogo de aritmética binária, prova de expansão, checagem dos rótulos fixos e adição em FinTM2. Preparou instanciações bit a bit para os três programas. |
| B | `/root/memory23` | Reutilização da infraestrutura histórica FinTM2 e conexão de leitura, alocação e projeções ao heap de ponteiros publicado. Compilou no namespace público e executou casos de teste de leitura e alocação. |
| C | `/root` | Fixação do commit público, reprodução limpa, limites de prefixo, codificação do controle, interfaces das três execuções, composição condicional de custo, leitura da resposta e pacote. |
| D | `/root/audit23` | Auditoria adversarial das tarifas, diferença entre parada e falha, risco de expansão exponencial de DAGs e reconciliação dos seis lemas com as três provas públicas. |

A reconciliação removeu a duplicação de um módulo histórico de endereços que havia sido recuperado por duas unidades. A análise de controle retém as referências estáticas e a proposta de saída usa apenas a lista materializada de cores, conforme o contraexemplo identificado na auditoria. A integração final classificou explicitamente as derivações FinTM2 e as derivações da linguagem intermediária.
