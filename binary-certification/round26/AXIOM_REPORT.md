# Relatório de axiomas

O Lean consultou individualmente 270 declarações de teorema da extensão, incluindo privadas e geradas, e os três teoremas RAM publicados. Foram verificadas 273 declarações distintas.

| Dependências registradas por `#print axioms` | Declarações |
|---|---:|
| Nenhuma | 177 |
| propext | 41 |
| Quot.sound; propext | 32 |
| Classical.choice; Quot.sound; propext | 23 |

O ambiente importado expôs 42 entradas auxiliares internas do compilador durante a enumeração. Elas estão registradas no log e ficam fora das dependências reportadas para todas as declarações consultadas. Os fontes novos passaram pela verificação sintática de declarações axiomáticas próprias e mecanismos de admissão.

As saídas literais e os enunciados dos teoremas RAM estão em [Round26Audit.log](logs/clean_20261220_143227/Round26Audit.log). A lista processável por declaração está em [axioms.json](logs/clean_20261220_143227/axioms.json).

Os relatórios históricos dos 6.567 teoremas públicos e das 1.583, 625 e 413 consultas das extensões anteriores permanecem em `base25/`. A auditoria atual verifica as dependências transitivas dos teoremas consultados no ambiente cujo projeto e dependências estão fixados. O manifesto do log também registra o fecho de imports dos módulos das extensões históricas usados pela rodada.
