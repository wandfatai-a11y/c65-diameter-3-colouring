# Reprodução independente

A base congelada é `PNP_Lean_25_D3.zip` com SHA-256 `327d5e9efb1d5dd1ac508949fa723301b75b0ff3ce1eb059a7d3079cc7672d2f`. O diretório `base25/` contém os mesmos arquivos, verificados individualmente. O projeto público fica em `base25/base24/base23/public` e o commit é `9018388031c8be726195937ab9dfe7c0681d4da1`.

Use Python 3, Git, a distribuição Lean 4.19.0 e as dependências exatas do `lake-manifest.json`. Uma cópia externa e compilada do projeto público deve ser preparada para preservar a árvore do manifesto. Caches de rodadas anteriores podem ser reconstruídos pelos scripts históricos. Execute o script histórico da rodada 24 em uma cópia de sua pasta, pois ele acrescenta logs. Use caminhos absolutos onde houver marcadores.

```text
python base25/base24/reproduce.py --project <projeto-publico> --bin <lean-bin> --cache <cache-23-24> --stage both
python base25/reproduce.py --project <projeto-publico> --bin <lean-bin> --base-cache <cache-23-24> --cache <cache-25> --logs <logs-25>
python reproduce.py --project <projeto-publico> --bin <lean-bin> --base-cache <cache-23-24> --r25-cache <cache-25> --cache <cache-26> --logs <logs-26>
```

O último script verifica hashes, revisões e axiomas, compila os módulos em um cache vazio e guarda todos os códigos de saída. Os logs entregues foram produzidos com os caches efetivamente verificados na sessão. Instruções de reprodução dos testes estão em [tests/README.md](tests/README.md), incluindo geração dos vetores e exportação da mesma ROM.

No projeto público, com `LEAN_PATH` contendo os três caches, execute também `lake env lean --run <entrega>/tests/NestedController.lean` e `lake env lean --run <entrega>/extension/Round26OutputTests.lean`. O primeiro compara a execução da tabela ao executor Lean com verificação de PC. O segundo executa FinTM2 diretamente com as amostras de resposta.

Para repetir os testes da máquina comum usando a ROM arquivada, execute o comando abaixo. O reprodutor otimizado reconhece ciclos físicos que consomem um bit repetido por volta e conta todas as transições correspondentes. O reprodutor independente `replay_rom.cjs` realiza uma transição por iteração. As contagens experimentais ficam separadas dos teoremas.

```text
python tests/run_grouped.py tests/common.rom <resultados.json> --fuel 2000000000000 --timeout 160 --workers 4
```
