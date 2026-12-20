# Relatório de axiomas — rodada 24

## Base pública e rodada 23

Os enunciados literais publicados permanecem em `base23/public/verification/MAIN_STATEMENTS.txt`. A reprodução desta rodada executou novamente o auditor de união em 6.567 declarações públicas do ambiente compilado, com as três consultas individuais abaixo.

```text
'SmallDiameterColoring.D3C65.c65_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SmallDiameterColoring.D3C65.Gain.c65g_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SmallDiameterColoring.D3C65.c65_identity_time_bound22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

O auditor de união registrou apenas `propext`, `Quot.sound` e `Classical.choice`. Os 27 módulos congelados da rodada 23 foram recompilados do zero em um novo cache de extensão, com código 0 e 1.583 declarações distintas consultadas individualmente. O log é `logs/replay_20261220T152724638264Z/Round23Axioms.log`. Os registros anteriores da mesma verificação também estão em `base23/logs`.

## Extensão da rodada 24

`Round24Audit.lean` imprime os tipos dos resultados centrais e percorre as declarações de teoremas nos módulos novos, inclusive privadas e equacionais. Para cada uma, emite uma consulta individual de axiomas. A reprodução aceita somente o subconjunto aplicável de `propext`, `Classical.choice` e `Quot.sound`. A verificação sintática dos fontes rejeita declarações próprias de axioma e atalhos antes de executar Lean.

A reprodução final verificou os 17 módulos da rodada 24 e auditou individualmente **625 declarações distintas**. A saída literal inclui os tipos dos novos resultados, em `logs/replay_20261220T153738466327Z/Round24Audit.log`. O índice por declaração está no `axioms.json` da mesma pasta. O auditor terminou com código 0. Os 24 testes `#guard` da extensão também passaram nos seus módulos.

Os logs de desenvolvimento são separados dos logs da reprodução final. Uma tentativa de elaboração que falha pode imprimir dependência de `sorryAx` no mecanismo de recuperação de erro do Lean. A aceitação da rodada exige código de saída 0 e a auditoria sem dependências proibidas. Os avisos de linter foram preservados.
