"""Render the independent C65 article as GitHub Markdown with Pandoc 3.6.4."""

import argparse
from pathlib import Path
import re
import subprocess


def end_group(text, begin):
    """Return the index of the closing brace of a TeX group."""
    depth = 0
    for m in re.finditer(r"\\[{}]|[{}]", text[begin:]):
        match m.group():
            case "{":
                depth += 1
            case "}":
                depth -= 1
                if depth == 0:
                    return begin + m.start()
    raise ValueError(f"Unclosed group at offset {begin}")


def macro_arguments(text, key):
    for m in re.finditer(r"\\" + key + r"\s*\{", text):
        first = m.end() - 1
        last = end_group(text, first)
        yield m.start(), last + 1, text[first + 1:last]


def replace_macros(text, macro, fn):
    for a, b, item in reversed(list(macro_arguments(text, macro))):
        text = text[:a] + fn(item) + text[b:]
    return text


def expand_inputs(text, base, chain=()):
    def include(m):
        candidate = (base / m.group(1)).resolve()
        if not candidate.suffix:
            candidate = candidate.with_suffix(".tex")
        if candidate in chain or base.resolve() not in candidate.parents:
            raise ValueError(f"Invalid TeX input: {candidate}")
        return expand_inputs(candidate.read_text(encoding="utf-8-sig"),
                             candidate.parent, (*chain, candidate))
    return re.sub(r"\\(?:input|include)\s*\{([^{}]+)\}", include, text)


def pandoc(exe, source, shift):
    args = [str(exe), "--from=latex-raw_tex",
            "--to=gfm-tex_math_gfm+tex_math_dollars",
            "--wrap=none", f"--shift-heading-level-by={shift}"]
    result = subprocess.run(args, input=source, encoding="utf-8", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    if result.stderr.strip():
        print(result.stderr.strip())
    return result.stdout.strip()


def transform(source, aux):
    preamble, body = source.split(r"\begin{document}", 1)
    body = body.rsplit(r"\end{document}", 1)[0]
    title = next(macro_arguments(preamble, "title"))[2]
    author = "Wandson Figueira de Ataide — Independent Researcher"
    date = ""
    title = re.sub(r"\s+", " ", title.replace(r"\\", " ")).strip()
    body = body.replace(r"\maketitle", "")
    body = body.replace(r"\begin{abstract}", r"\section*{Abstract}").replace(r"\end{abstract}", "")

    bib_start = re.search(r"\\begin\{thebibliography\}\{[^}]*\}", body)
    if bib_start is None:
        raise ValueError("Expected a bibliography in the article")
    head = body[:bib_start.start()]
    bib, tail = body[bib_start.end():].split(r"\end{thebibliography}", 1)
    pieces = re.split(r"\\bibitem\{([^}]+)\}", bib)
    citations = {k: i for i, k in enumerate(pieces[1::2], 1)}
    if len(citations) != len(pieces[1::2]):
        raise ValueError("Duplicate citation key")
    refs = {key: val for key, val in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}", aux)}

    section = 0
    for heading in re.finditer(r"\\section\*?\{[^}]+\}(?:\\label\{([^}]+)\})?", head):
        if "\\section*" not in heading.group():
            section += 1
        if heading[1]:
            refs.setdefault(heading[1],str(section))

    for idx,m in enumerate(re.finditer(r"\\begin\{(?:theorem|corollary)\}(?:\[[^\]]+\])?\\label\{([^}]+)\}",head),1):
        refs.setdefault(m[1],str(idx))

    def citation(keys):
        links = [r"\href{#bib-" + k + "}{" + str(citations[k]) + "}"
                 for k in re.split(r"\s*,\s*", keys.strip())]
        return "[" + ", ".join(links) + "]"

    def ref(key):
        label = refs.get(key)
        if label is None:
            label = key.replace(":", " ")
        anchor = key
        if key.startswith("eq:"):
            anchor = key.replace(":", "-")
        return r"\href{#" + anchor + "}{" + label + "}"

    head = re.sub(r"\\cite\[([^\]]+)\]\{([^}]+)\}",
                  lambda m: citation(m[2]) + " (" + m[1] + ")", head)
    head = replace_macros(head, "cite", citation)
    head = replace_macros(head, "eqref", lambda k: "(" + ref(k) + ")")
    head = replace_macros(head, "ref", ref)
    references = r"\section{References}" + "\n"
    for key, entry in zip(pieces[1::2], pieces[2::2]):
        references += (r"\hypertarget{bib-" + key + "}{}\n" + r"\subsection{Reference " +
                       str(citations[key]) + "}\n" + entry.strip() + "\n\n")
    for section in ("section", "subsection", "subsubsection", "paragraph"):
        for a,b,_ in reversed(list(macro_arguments(head,section))):
            m=re.match(r"\s*\\label\{([^}]+)\}",head[b:])
            if m:
                head=head[:a]+r"\hypertarget{"+m[1]+"}{}\n\n"+head[a:b]+head[b+m.end():]
    body = head + references + tail
    body = re.sub(r"\\(?:cite)\s*\{([^{}]+)\}", lambda m: citation(m[1]), body)
    body = replace_macros(body, "eqref", lambda k: "(" + ref(k) + ")")
    body = replace_macros(body, "ref", ref)
    body = re.sub(
        r"(\\(?:section|subsection|subsubsection|paragraph)\{[^{}]*\})\s*\\label\{([^{}]+)\}",
        lambda m: r"\hypertarget{" + m[2] + "}{}" + "\n\n" + m[1], body
    )
    body = re.sub(
        r"\\label\{(?!eq:)([^{}]+)\}",
        lambda m: r"\hypertarget{" + m[1] + "}{}", body
    )

    for name, label in [("leanref", "Lean"), ("leanpartial", "Lean (partial)")]:
        body = replace_macros(body, name, lambda s: "\n\n" + r"\textbf{" + label + ".} " + s + "\n\n")

    # Make equation labels explicit HTML anchors outside the math environments.
    equation = re.compile(r"\\begin\{(equation\*?|align\*?)\}.*?\\end\{\1\}", re.S)
    anchors = {}
    def move_label(m):
        chunk = m.group()
        labels = list(macro_arguments(chunk,"label"))
        for a,b,key in reversed(labels):
            anchors[key] = key.replace(":", "-")
            chunk = chunk[:a] + chunk[b:]
        raw_ids = "".join(r"\hypertarget{" + anchors[key] + "}{}" for _,_,key in labels)
        return raw_ids + "\n" + chunk if raw_ids else chunk
    body = equation.sub(move_label, body)
    def simplified_table(m):
        table=m.group().replace(r"> {\raggedright\arraybackslash}", "")
        table=table.replace(r">{\raggedright\arraybackslash}", "")
        table=re.sub(r"\\endfirsthead[\s\S]*?\\endhead","",table)
        return table
    body=re.sub(r"\\begin\{longtable\}[\s\S]*?\\end\{longtable\}",simplified_table,body)
    body=body.replace(r"\appendix","")

    # Fix use of custom code inside both rendered text and time-bound equations.
    math = re.compile(r"\\\[(.*?)\\\]|\\\((.*?)\\\)|(?<!\\)\$(?:\\.|[^$])*?(?<!\\)\$|"
                      r"\\begin\{(?:equation\*?|align\*?|gather\*?)\}.*?\\end\{(?:equation\*?|align\*?|gather\*?)\}", re.S)
    def math_code(m):
        return replace_macros(m.group(), "code", lambda x: r"\mathtt{" + x.replace("_",r"\_") + "}")
    body = math.sub(math_code, body)
    body = replace_macros(body, "code", lambda s: r"\texttt{" + s.replace("_",r"\_") + "}")
    body = body.replace(r"\PsiF", r"\Psi")
    supported = "\n".join(re.findall(r"(?m)^\\newtheorem(?:\*)?\{[^}]+\}(?:\[[^\]]+\])?\{[^}]+\}", preamble))
    return title, author, date, supported + "\n" + body


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--pandoc", type=Path, required=True)
    p.add_argument("--aux", type=Path)
    args = p.parse_args()
    version = subprocess.check_output([str(args.pandoc.resolve()), "--version"], encoding="utf-8").splitlines()[0]
    assert version in {"pandoc 3.6.4","pandoc.exe 3.6.4"}, version
    original = args.source.read_text(encoding="utf-8-sig")
    route = (args.source.parent / "C65_ROUTE.tex").read_text(encoding="utf-8")
    caption = next(macro_arguments(route, "caption"))[2]
    figure = (
        r"\hypertarget{fig:migration-main}{}" + "\n\n"
        + r"\includegraphics{migration.png}" + "\n\n"
        + r"\textbf{Figure 1.} " + caption + "\n"
    )
    common = (args.source.parent / "C65_BODY.tex").read_text(encoding="utf-8")
    original = original.replace(r"\input{C65_BODY}", common.replace(r"\input{C65_ROUTE}", figure))
    bbl = args.source.with_suffix(".bbl").read_text(encoding="utf-8")
    original = re.sub(
        r"\\bibliographystyle\{[^{}]+\}\s*\\bibliography\{[^{}]+\}",
        lambda _: bbl, original, count=1
    )
    merged = expand_inputs(original, args.source.parent)
    aux = args.aux.read_text(encoding="utf-8-sig") if args.aux else ""
    title, author, date, body = transform(merged,aux)
    lines = [f"# {pandoc(args.pandoc.resolve(),title,0)}", "",
             pandoc(args.pandoc.resolve(),author,0), "",
             pandoc(args.pandoc.resolve(),date,0), "",
             f"*Markdown rendering generated from {args.source.name}. The LaTeX source is authoritative.*", "",
             pandoc(args.pandoc.resolve(),body,1), ""]
    output = "\n".join(lines)
    # Empty span anchors generated for LaTeX references are made explicit on GitHub.
    output=re.sub(r'<span id="([^"]+)"></span>',r'<a name="\1"></a>',output)
    output=re.sub(r'<div id="([^"]+)">\n\s*</div>',r'<a name="\1"></a>',output)
    output=re.sub(r'\s*\$\$([\s\S]*?)\$\$\s*',
                  lambda m: "\n\n$$\n"+m[1].strip()+"\n$$\n\n",output)
    output = output.replace("![image](migration.png)", "![B2 and B3 witnesses on one live route](migration.png)")
    refs=set(re.findall(r'\]\(#([^)]+)\)',output))
    anchors=set(re.findall(r'<(?:a|div|span) (?:name|id)="([^"]+)"',output))
    if refs-anchors:
        raise ValueError(f"Unresolved internal Markdown references: {sorted(refs-anchors)}")
    assert '{=latex}' not in output
    for token in ["Abstract", "References", "Wandson Figueira de Ataide", "articleRuntimeCoefficient20",
                  "answerVal20"]:
        if token not in output:
            raise ValueError(f"Generated Markdown lost {token!r}")
    args.out.write_text(output,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    main()
