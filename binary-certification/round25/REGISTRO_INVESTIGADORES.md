# Registro dos investigadores

Quatro pesquisadores efetivos, contando o coordenador, trabalharam na mesma cópia isolada. As três unidades delegadas rodaram simultaneamente com a unidade de integração durante parte da rodada. Os subagentes usaram o modelo herdado da sessão. A interface não expôs identificadores de modelo independentes.

| Unidade | Responsável na sessão | Resultado reconciliado |
|---|---|---|
| A, transições | `dispatch25` | Parser de referências, projeção física do heap, sinal de falha, `.var 0`, `.fst`, `.snd`, custo em microinstruções. Estabilizou a interface de projeção antes da ligação à saída. |
| B, código e frames | `control25` | Catálogo estático, indexação por posição certificada, leitor de registro de chamada, extração da palavra externa do frame e correspondência com o passo da fonte. |
| C, entrada e saída | Coordenador | Verificação e extração da base, ligação da rotina de projeção ao carregador e à emissão física, verificação dos casos curtos e testes, auditoria final e empacotamento. |
| D, custos | `cost25` | Comprimento e carregamento da entrada escolhida, tarifa de inicialização, todos os prefixos alcançáveis e absorção do custo polinomial fixo. Também elaborou os relatórios de modelo e correspondência. |

A reconciliação usou o leitor de A diretamente em C, o mesmo protocolo de heap booleano e referências delimitadas e as rotinas de portas comuns à unidade B. A unidade D auditou a fronteira entre os traços tarifados e os trechos em FinTM2. A entrega passou por uma reprodução limpa central. A participação dos subagentes é investigação colaborativa.

