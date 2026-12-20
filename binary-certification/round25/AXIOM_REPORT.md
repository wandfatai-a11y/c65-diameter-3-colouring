# Relatório de axiomas

O Lean consultou individualmente 413 declarações de teorema da extensão, incluindo privadas e geradas, e os três teoremas RAM publicados. Foram verificadas 416 declarações distintas.

| Dependências registradas por `#print axioms` | Declarações |
|---|---:|
| Nenhuma | 105 |
| propext | 43 |
| Quot.sound; propext | 49 |
| Classical.choice; Quot.sound; propext | 219 |

O ambiente importado expôs 71 entradas auxiliares internas do compilador durante a enumeração. Elas estão registradas no log e ficam fora das dependências reportadas para todas as declarações consultadas. Os fontes novos passaram pela verificação sintática de declarações axiomáticas próprias e mecanismos de admissão.

As saídas literais e os enunciados dos teoremas RAM estão em [Round25Audit.log](logs/clean_20261220_130424/Round25Audit.log). A lista processável por declaração está em [axioms.json](logs/clean_20261220_130424/axioms.json).

Os relatórios históricos dos 6.567 teoremas públicos e das 1.583 e 625 consultas das extensões anteriores permanecem em `base24/`. A auditoria atual verifica as dependências transitivas dos teoremas consultados no ambiente cujo projeto e dependências estão fixados. O manifesto do log também registra o fecho de imports dos módulos das extensões históricas usados pela rodada.
