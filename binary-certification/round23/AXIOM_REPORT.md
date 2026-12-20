# Relatório de axiomas — rodada 23

## Teoremas publicados

Os enunciados literais estão em `public/verification/MAIN_STATEMENTS.txt` e foram impressos novamente em `public_statements.log`. A lista pública de consultas tem 6.567 nomes em `public/ReleaseAxioms.lean`. `AuditPublicUnion.lean` confirmou os 6.567 nomes no ambiente compilado e percorreu a união das dependências por meio do coletor do próprio Lean. A união contém apenas `propext`, `Classical.choice` e `Quot.sound`. O log `PUBLIC_AX_UNION_FINAL.log` tem código de saída 0.

A reprodução padrão executa a auditoria por união e as três consultas individuais abaixo. A opção `--individual-public-axioms` também compara cada consulta do conjunto público com `public/verification/EXPECTED_AXIOMS.json`. As tentativas demoradas de repetir a lista individual inteira foram interrompidas após a confirmação por união. A auditoria individual congelada da publicação permanece no pacote público.

```text
'SmallDiameterColoring.D3C65.c65_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SmallDiameterColoring.D3C65.Gain.c65g_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SmallDiameterColoring.D3C65.c65_identity_time_bound22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Extensão

`Round23Axioms.lean` enumera os módulos de extensão no ambiente importado e roda `#print axioms` para todas as declarações de teorema, incluindo teoremas privados e equações geradas pelo Lean. Os comandos dos módulos também registram os enunciados e as dependências dos resultados centrais. A reprodução rejeita qualquer dependência fora de `propext`, `Classical.choice` e `Quot.sound`, e executa uma varredura fonte por declarações próprias de axioma e atalhos. A auditoria cobre as dependências transitivas efetivas das provas impressas.

A execução final recompilou os 27 módulos no namespace público, com código de saída 0 em todos. Foram auditadas 1.583 declarações distintas por consultas individuais. As saídas literais estão em `logs/20261220T071046065924Z/Round23Axioms.log`, e o resultado por nome está em `extension_axioms.json` na mesma pasta. A inspeção de tipos está em `Round23Statements.log`. O log público correspondente está em `logs/20261220T071704718132Z/public_axiom_union.log`.

Na tentativa parcial inicial, o auditor de ambiente encontrou uma declaração interna de especialização do compilador para um fragmento FinTM2. A tentativa está em `logs/PREFIX_AXIOM_SMOKE.log`. A versão final distingue registros internos do compilador de axiomas declarados pelo autor. As consultas aos teoremas continuam a rejeitar dependências não autorizadas. A versão parcial corrigida já passou em `logs/PREFIX_AXIOM_SMOKE_FINAL.log`. Os testes executáveis são evidência adicional e não substituem as provas.

## Limite do certificado

Os teoremas de composição expõem como hipótese a simulação local com transições implementadas, ou o majorante ainda a demonstrar. Nenhum desses parâmetros é um axioma do projeto. Eles permanecem obrigações para afirmar os três teoremas binários completos.
