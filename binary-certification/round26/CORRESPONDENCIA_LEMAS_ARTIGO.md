# Correspondência entre artigo e Lean

O namespace usado é `SmallDiameterColoring`. As hipóteses de diâmetro, os estados canônicos, os algoritmos e as medidas residuais dos artigos permanecem conforme a versão pública preservada.

| Lema | Certificação preservada | Alcance nesta rodada |
|---|---|---|
| L01 | O terminal executável é a redução para 2-SAT com eliminação e canonicalização. | A máquina usa o mesmo programa fonte expandido. A execução FinTM2 ainda precisa de simulação; a rodada não certifica um terminal por SCC. |
| L14 | `D3C65.c65_time_bound` no modelo RAM tarifado. | Variante ordinária selecionada com `00`. A certificação binária do limite continua pendente. |
| G05 | `D3C65.Gain.c65g_time_bound` no modelo RAM tarifado, incluindo as tabelas de restrições. | Variante generalizada selecionada com `01`. O controlador consome as tabelas da entrada. A cota binária continua pendente. |
| G06 | `D3C65.c65_identity_time_bound22` para coloração ordinária via a especialização de C65-G. | Variante de identidade selecionada com `10`. A lacuna binária segue aberta. |

Os testes exercitam código do próprio artigo, com entradas serializadas e comparações contra os programas fonte. O resultado metodológico é a integração de uma máquina executável e a delimitação da prova que deve ligá-la à fonte. A classificação dos lemas permanece a dos resultados RAM preservados, com as lacunas binárias explícitas.
