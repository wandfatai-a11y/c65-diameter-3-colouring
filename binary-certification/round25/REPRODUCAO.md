# Reprodução independente

O arquivo base oficial é `PNP_Lean_24_D3.zip`, SHA-256 `5257c39901339796c782a0c064df7b00d632ea1d7fa8d68b7e0e626385712638`. Sua árvore foi extraída em `base24/` mantendo os bytes de cada entrada. O manifesto histórico lista 895 entradas. O manifesto desta rodada inclui também o próprio manifesto histórico.

A reprodução usa Python 3, Git, Lean 4.19.0 e Lake. O projeto público, com as versões exatas e o manifesto Lake, está em `base24/base23/public`. Prepare uma cópia de trabalho externa à entrega. Use as dependências fixadas pelo `lake-manifest.json`. Execute as verificações da base com o script preservado e então a extensão nova. Os nomes abaixo são exemplos de caminhos absolutos.

```text
python base24/reproduce.py --project <copia-publica> --bin <lean-4.19.0-bin> --cache <cache-base-novo> --stage both
python reproduce.py --project <copia-publica> --bin <lean-4.19.0-bin> --base-cache <cache-base-novo> --cache <cache-r25-novo> --logs <logs-novos>
```

Se a entrega estiver sendo auditada byte a byte, execute o primeiro script sobre uma cópia de `base24`. Ele grava resultados adicionais na própria árvore. Os parâmetros `--cache` e `--logs` da rodada 25 devem apontar para diretórios novos. O projeto público pode ser reconstruído do commit `9018388031c8be726195937ab9dfe7c0681d4da1`. O script da extensão verifica os arquivos pelo manifesto público e testa as revisões de cada pacote Lake.

Na reprodução entregue, o cache histórico compilado foi reaproveitado e o cache da extensão começou vazio. O script gera um arquivo por comando, os tempos, códigos de saída, nomes transitivos das dependências históricas da extensão e as consultas individuais de axiomas. Os logs também preservam as tentativas de desenvolvimento e a primeira reprodução da extensão antes do ajuste do coletor.
