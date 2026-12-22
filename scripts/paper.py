"""Build Paper 1 standalone KO/EN HTML print sources and PDFs (read-only on manuscripts & bib)."""
from html import escape, unescape as html_unescape
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


def _find_pandoc():
    p = shutil.which("pandoc")
    if p:
        return p
    try:
        import pypandoc
        return pypandoc.get_pandoc_path()
    except Exception:
        return "pandoc"

ROOT = Path(__file__).resolve().parents[1]
D = ROOT / "paper"

# WeasyPrint ignores word-break: keep-all, so Korean words are kept intact by
# placing U+2060 WORD JOINER between adjacent Hangul syllables in text nodes.
# Code listings (<pre>) keep their original spacing. The joiner is invisible
# and is not present in extracted PDF text.
HANGUL = "\uac00-\ud7a3"
_JOIN = re.compile(f"(?<=[{HANGUL}])(?=[{HANGUL}])")


def keep_korean_words(doc_html):
    parts = re.split(r"(<[^>]+>)", doc_html)
    in_pre = 0
    for i, part in enumerate(parts):
        if part.startswith("<"):
            if re.match(r"<pre\b", part):
                in_pre += 1
            elif re.match(r"</pre\b", part):
                in_pre -= 1
            continue
        if in_pre or not part:
            continue
        parts[i] = _JOIN.sub("\u2060", part)
    return "".join(parts)


# Presentation-only math typesetting for plain-text formula blocks.
SCRIPT_WORDS = {"max", "min", "Sign"}


def _script(kind, body):
    return f'<{kind} class="m">{escape(body)}</{kind}>'


def mathify(code):
    out, i, n = [], 0, len(code)
    while i < n:
        ch = code[i]
        if ch == "_" and out:
            m = re.search(r"[A-Za-z]+", code[:i][::-1])
            word = m.group()[::-1] if m and code[i - 1].isalpha() else ""
            rest = code[i + 1 :]
            mm = re.match(r"\(([^()]*)\)|\{([^{}]*)\}|([A-Za-z0-9]+)", rest)
            body0 = next((g for g in mm.groups() if g is not None), "") if mm else ""
            if mm and (len(word) == 1 or (word in SCRIPT_WORDS and len(body0) == 1)):
                body = next(g for g in mm.groups() if g is not None)
                out.append(_script("sub", body))
                i += 1 + len(mm.group())
                continue
        if ch == "^" and i > 0 and (code[i - 1].isalnum()):
            mm = re.match(r"[A-Za-z0-9]+", code[i + 1 :])
            if mm:
                out.append(_script("sup", mm.group()))
                i += 1 + len(mm.group())
                continue
        out.append(escape(ch))
        i += 1
    return "".join(out)


def typeset_blocks(fragment):
    def repl(m):
        attrs, body = m.group(1), m.group(2)
        raw = html_unescape(body)
        if not attrs or 'class="text"' in attrs:
            return f'<pre class="formula"><code>{mathify(raw)}</code></pre>'
        return m.group(0)

    return re.sub(r"<pre([^>]*)><code>(.*?)</code></pre>", repl, fragment, flags=re.S)


def load_reference_urls():
    """Load verified URLs from agents/sources.jsonl and paper/references.bib (read-only)."""
    urls = {}
    sources_path = ROOT / "agents" / "sources.jsonl"
    if sources_path.exists():
        for line in sources_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                s = json.loads(line)
                urls[s["id"]] = s["url"]
    bib_path = D / "references.bib"
    if bib_path.exists():
        bib_text = bib_path.read_text(encoding="utf-8")
        for m in re.finditer(r"@\w+\{([^,\s]+),([\s\S]*?)\n\}", bib_text):
            key, body = m.group(1), m.group(2)
            if key in urls:
                continue
            um = re.search(r"\burl\s*=\s*\{([^}]+)\}", body)
            if um:
                urls[key] = um.group(1).strip()
            else:
                dm = re.search(r"\bdoi\s*=\s*\{([^}]+)\}", body)
                if dm:
                    urls[key] = "https://doi.org/" + dm.group(1).strip()
    return urls


REF_URLS = load_reference_urls()

LANG_CONFIG = {
    "ko": {
        "manuscript": D / "manuscript.ko.md",
        "pdf": D / "agent-ifc-boundaries.pdf",
        "html": ROOT / "tmp" / "print.html",
        "title": "누가 말하는가가 중요하다: 다중 주체 LLM 에이전트 시스템에서의 발신자 선택 누출과 망각 스케줄링",
        "running_title": "누가 말하는가가 중요하다 · Paper 1 (2026.12)",
        "header_left": "IFC / DIFC",
        "header_first": "PAPER 1 · RESEARCH ARTICLE",
        "refs_heading": "참고문헌",
        "refs_note": "본 문헌 목록은 원문 검증을 거친 39편(핵심 1차 문헌 24편 및 Paper 1 보강 15편)으로, 각 항목은 확인된 1차 출처로 연결된다.",
        "join_ko": True,
    },
    "en": {
        "manuscript": D / "manuscript.en.md",
        "pdf": D / "agent-ifc-boundaries.en.pdf",
        "html": ROOT / "tmp" / "print.en.html",
        "title": "Who Speaks Matters: Sender-Selection Leakage and Oblivious Scheduling in Multi-Principal LLM Agent Systems",
        "running_title": "Who Speaks Matters · Paper 1 (Dec 2026)",
        "header_left": "IFC / DIFC",
        "header_first": "PAPER 1 · RESEARCH ARTICLE",
        "refs_heading": "References",
        "refs_note": "All 39 verified entries (24 core primary sources and 15 Paper 1 related-work additions) link directly to their primary sources.",
        "join_ko": False,
    },
}


def _preprocess_md(md, lang="ko"):
    # Replace citation keys [S01]..[S71] and [bibkey] with inline HTML anchors
    # so adjacent parentheses like [sankar2026leanguard](...) are never misparsed
    # as broken markdown links.
    def _cite_repl(m):
        key = m.group(1)
        url = REF_URLS.get(key)
        if url:
            return f'<a class="cite" href="{escape(url, quote=True)}">{escape(key)}</a>'
        return m.group(0)

    # Avoid replacing inside code spans by splitting on backticks
    lines_out = []
    in_fence = False
    for line in md.split("\n"):
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            lines_out.append(line)
            continue
        if in_fence:
            lines_out.append(line)
            continue
        # Escape pipes inside inline code on table rows
        if line.lstrip().startswith("|"):
            parts = line.split("`")
            for k in range(1, len(parts), 2):
                parts[k] = parts[k].replace("|", "\\|")
            line = "`".join(parts)
        if lang == "en":
            line = line.replace("kairose의 iMac", "kairose's iMac")
        # CommonMark right-flanking bold fix before Hangul (handles **`100.0%`**를 too)
        line = re.sub(r"(\*\*[^*\n]+?[^\s*,;:]\*\*)(?=[\uac00-\ud7a3])", r"\1<!-- -->", line)
        # Replace citations outside inline code spans
        parts = line.split("`")
        for k in range(0, len(parts), 2):
            parts[k] = re.sub(r"\[(S\d+|[a-z]+\d{4}[a-z]*)\]", _cite_repl, parts[k])
        lines_out.append("`".join(parts))
    return "\n".join(lines_out)


def _fix_unconverted_math(html):
    def _tex_inline(tex):
        t = html_unescape(tex).strip()
        t = t.replace(r"\left", "").replace(r"\right", "")
        t = re.sub(r"\\(sum|prod)_\{([^{}]*)\}\^\{([^{}]*)\}",
                   lambda m: ('<span class="sumop"><span class="sp">' + _tex_inline(m.group(3)) +
                              '</span><span class="sg">' + ("∑" if m.group(1) == "sum" else "∏") +
                              '</span><span class="sb">' + _tex_inline(m.group(2)) + "</span></span>"), t)
        t = re.sub(r"(?<=[\w}])\s*-\s*(?=\w)", "−", t)
        syms = {r"\leq": "≤", r"\le": "≤", r"\geq": "≥", r"\ge": "≥", r"\varepsilon": "ε",
                r"\epsilon": "ε", r"\sum": "∑", r"\cdot": "·", r"\Rightarrow": "⇒", r"\to": "→",
                r"\pi": "π", r"\in": "∈", r"\times": "×", r"\neq": "≠", r"\mid": "∣"}
        for k in sorted(syms, key=len, reverse=True):
            t = t.replace(k, syms[k])
        # protect generated spans while italicising bare letters
        def _outside_tags(txt, fn):
            chunks = re.split(r"(<[^>]+>)", txt)
            return "".join(c if c.startswith("<") else fn(c) for c in chunks)

        t = _outside_tags(t, lambda c: re.sub(r"_\{([^{}]*)\}|_(\w)", lambda m: "<sub>" + _tex_inline(m.group(1) or m.group(2)) + "</sub>", c))
        t = _outside_tags(t, lambda c: re.sub(r"\^\{([^{}]*)\}|\^(\w)", lambda m: "<sup>" + _tex_inline(m.group(1) or m.group(2)) + "</sup>", c))
        t = _outside_tags(t, lambda c: re.sub(r"([A-Za-zε])", r"<em>\1</em>", c))
        return t

    def repl(m):
        return '<span class="math inline">' + _tex_inline(m.group(1)) + "</span>"

    return re.sub(r'<span class="math inline">\$(.*?)\$</span>', repl, html, flags=re.S)



def md_to_html(md, lang="ko"):
    pre = _preprocess_md(md, lang=lang)
    html = subprocess.check_output(
        [_find_pandoc(), "-f", "gfm-smart", "-t", "html5", "--wrap=none", "--syntax-highlighting=none"],
        input=pre,
        text=True,
    )
    html = typeset_blocks(html)
    # Pandoc's HTML writer cannot render \sum/\prod with both lower and upper
    # limits (\sum_{t=1}^{n}) and leaves raw TeX. Re-typeset such unconverted
    # inline math spans as HTML (presentation only; source text unchanged).
    html = _fix_unconverted_math(html)
    # Tag wide tables (>= 6 columns) for tailored compact typography
    def _tag_table(m):
        tbl = m.group(0)
        thead = re.search(r"<thead[\s\S]*?</thead>", tbl)
        cols = len(re.findall(r"<th\b", thead.group(0))) if thead else 0
        if cols >= 6:
            # Cross-model comparison tables (first column "model (N calls)") get a
            # wider first column so the model label stays on one line.
            extra = " model-col" if re.search(r"<td[^>]*>\s*<code>[^<]*:\d+b</code>", tbl) else ""
            return tbl.replace("<table", f'<table class="wide-table cols-{cols}{extra}"', 1)
        return tbl.replace("<table", f'<table class="std-table cols-{cols}"', 1)

    html = re.sub(r"<table\b[\s\S]*?</table>", _tag_table, html)
    # c30: keep short parenthetical annotations such as "(+1/brd)" / "(+1/건)" on one line in table cells
    html = re.sub(r"\(\+1/(brd|건)\)", lambda m: '<span class="nowrap">' + m.group(0) + '</span>', html)
    # Allow long hex digests/hashes inside <code> to wrap cleanly without stretching justified lines
    # Let long snake_case identifiers in inline code break after "_" so justified
    # English lines are not stretched into rivers (invisible <wbr>, text unchanged).
    def _wbr_code(m):
        inner = m.group(1)
        if "_" in inner and len(inner) >= 18:
            inner = inner.replace("_", "_<wbr>")
        return "<code>" + inner + "</code>"

    html = re.sub(r"<code>([^<]*)</code>", _wbr_code, html)
    html = re.sub(r"<code>([0-9a-f]{32,})</code>", r'<code class="hash">\1</code>', html)
    # Left-align paragraphs/list items containing 64-char SHA-256 hashes so justification never stretches preceding words
    html = re.sub(r'<(p|li)>((?:(?!</\1>).)*?<code class="hash">)', r'<\1 class="has-hash">\2', html, flags=re.S)
    # Left-align paragraphs/list items holding long identifiers so justification
    # never stretches a line into rivers around them.
    def _long_ident(m):
        tag, body = m.group(1), m.group(2)
        if 'class="has-hash"' in m.group(0):
            return m.group(0)
        codes = [re.sub(r"<[^>]+>", "", c) for c in re.findall(r"<code\b[^>]*>(.*?)</code>", body, flags=re.S)]
        # c39: KO only — paragraphs with long hyphenated code identifiers (>= 19 chars,
        # e.g. SharedQueue-HalfIsolated) are left-aligned so justified lines are not stretched into rivers.
        _lim = 28
        if any(len(c.replace("<wbr>", "")) >= _lim for c in codes) or (
                lang == "ko" and any("-" in c and len(c.replace("<wbr>", "")) >= 19 for c in codes)):
            return f'<{tag} class="has-hash">{body}</{tag}>'
        return m.group(0)

    html = re.sub(r"<(p|li)>(.*?)</\1>", _long_ident, html, flags=re.S)
    return html


def build_title_and_abstract(front_md, lang="ko"):
    """Split front matter (title, subtitle, meta, abstract) into clean semantic blocks."""
    m = re.search(r"^###\s+(초록|Abstract)\s*$", front_md, flags=re.M)
    if not m:
        return f'<section class="title-block">{md_to_html(front_md, lang=lang)}</section>'
    header_md = front_md[: m.start()].strip()
    abstract_md = front_md[m.start() :].strip()
    return (
        f'<section class="title-block">{md_to_html(header_md, lang=lang)}</section>'
        f'<section class="abstract-box">{md_to_html(abstract_md, lang=lang)}</section>'
    )


def build_references_html(refs_md, cfg):
    """Render the 86 verified references in a compact 2-column academic bibliography."""
    # Strip trailing markdown link definitions ([S01]: https://...)
    lines = [l for l in refs_md.split("\n") if not re.match(r"^\[S\d+\]:\s+\S+", l)]
    cleaned = "\n".join(lines)

    s_entries = []
    add_heading = None
    add_entries = []
    in_add = False

    for line in cleaned.split("\n"):
        s = line.strip()
        if not s or re.match(r"^#\s+(참고문헌|References)\b", s):
            continue
        if s.startswith("### "):
            add_heading = s[4:].strip()
            # Clean backticks in heading
            add_heading = re.sub(r"`([^`]+)`", r"<code>\1</code>", escape(add_heading))
            in_add = True
            continue
        m_s = re.match(r"^\*\*\[(S\d+)\]\*\*\s*(.+)$", s)
        if m_s:
            key, rest = m_s.group(1), m_s.group(2)
            url = REF_URLS.get(key, "")
            s_entries.append((key, rest, url))
            continue
        m_a = re.match(r"^-\s+\*\*\[([^\]]+)\]\*\*\s*(.+)$", s)
        if m_a:
            key, rest = m_a.group(1), m_a.group(2)
            url = REF_URLS.get(key, "")
            add_entries.append((key, rest, url))
            continue

    def _fmt_text(txt):
        # Convert *italic* to <em>italic</em> safely
        esc = escape(txt)
        esc = re.sub(r"\*([^*]+)\*", r"<em>\1</em>", esc)
        return esc

    def _render_item(key, rest, url):
        body = _fmt_text(rest)
        if url:
            return (
                f'<div class="ref-item">'
                f'<a class="ref-key" href="{escape(url, quote=True)}">[{escape(key)}]</a> '
                f'<span class="ref-body">{body}</span>'
                f"</div>"
            )
        return (
            f'<div class="ref-item">'
            f'<span class="ref-key">[{escape(key)}]</span> '
            f'<span class="ref-body">{body}</span>'
            f"</div>"
        )

    parts = [
        f'<section class="references">',
        f'<h2 class="refs-title">{escape(cfg["refs_heading"])}</h2>',
        f'<p class="refnote">{escape(cfg["refs_note"])}</p>',
        '<div class="ref-list">',
    ]
    for key, rest, url in s_entries:
        parts.append(_render_item(key, rest, url))
    if add_entries:
        if add_heading:
            parts.append(f'<div class="ref-subhead">{add_heading}</div>')
        for key, rest, url in add_entries:
            parts.append(_render_item(key, rest, url))
    parts.append("</div></section>")
    return "".join(parts)


def build_lang(lang, refs_only=False, html_only=False):
    cfg = LANG_CONFIG[lang]
    if refs_only:
        print(f"[{lang}] --refs-only skipped: references are maintained directly in paper/references.bib and {cfg['manuscript'].name}.")
        return

    raw = cfg["manuscript"].read_text(encoding="utf-8")
    if "<!-- bibliography -->" in raw:
        body_all, refs_md = raw.split("<!-- bibliography -->", 1)
    else:
        m_ref = re.search(r"^#\s+(참고문헌|References)\s*$", raw, flags=re.M)
        body_all = raw[: m_ref.start()] if m_ref else raw
        refs_md = raw[m_ref.start() :] if m_ref else ""

    # Separate title/abstract from main body at the first horizontal rule (---)
    hr_match = re.search(r"^---\s*$", body_all, flags=re.M)
    if hr_match:
        front_md = body_all[: hr_match.start()].strip()
        sections_md = body_all[hr_match.end() :].strip()
    else:
        front_md = ""
        sections_md = body_all.strip()

    # Remove remaining bare '---' section dividers (replaced by CSS h2 spacing)
    sections_md = re.sub(r"^---\s*$", "", sections_md, flags=re.M)

    front_html = build_title_and_abstract(front_md, lang=lang)
    body_html = f'<section class="paper-body">{md_to_html(sections_md, lang=lang)}</section>'
    refs_html = build_references_html(refs_md, cfg)

    full_body = front_html + body_html + refs_html
    if cfg["join_ko"]:
        full_body = keep_korean_words(full_body)

    css = (D / "print.css").read_text(encoding="utf-8")
    # Inject language-specific running header/footer strings via CSS custom variables / @page rules
    page_vars = (
        f'@page {{ @top-left {{ content: "{cfg["header_left"]}"; }} '
        f'@bottom-left {{ content: "{cfg["running_title"]}"; }} }}\n'
        f'@page :first {{ @top-right {{ content: "{cfg["header_first"]}"; }} }}\n'
    )

    html = (
        f'<!doctype html><html lang="{lang}"><meta charset="utf-8">'
        f'<title>{escape(cfg["title"])}</title><style>'
        + css
        + "\n"
        + page_vars
        + "</style><body>"
        + full_body
        + "</body></html>"
    )

    out_dir = ROOT / "tmp"
    out_dir.mkdir(exist_ok=True)
    source = cfg["html"]
    source.write_text(html, encoding="utf-8")
    if html_only:
        print(f"[{lang}] wrote {source}")
        return

    from weasyprint import HTML

    doc = HTML(filename=str(source)).render()
    n_pages = len(doc.pages)
    overflows = []
    refs_start_page = None

    for i, page in enumerate(doc.pages, 1):
        max_x = 0.0
        max_y = 0.0
        for box in page._page_box.descendants():
            tag = getattr(box, "element_tag", None)
            if not tag or tag in ("html", "body", "@page"):
                continue
            cls = ""
            if getattr(box, "element", None) is not None:
                cls = box.element.attrib.get("class", "")
            if "refs-title" in cls and refs_start_page is None:
                refs_start_page = i
            x_mm = (box.position_x + box.width) * 25.4 / 96
            y_mm = (box.position_y + box.height) * 25.4 / 96
            if x_mm > max_x:
                max_x = x_mm
            if y_mm > max_y:
                max_y = y_mm
        # Page is 210mm x 297mm; content box ends at x=193mm, y=280mm
        if max_x > 195.5 or max_y > 282.5:
            overflows.append((i, round(max_x, 1), round(max_y, 1)))
        print(f"[{lang}] page {i:02d}/{n_pages:02d}: max_x={max_x:.1f}mm, max_y={max_y:.1f}mm")

    doc.write_pdf(str(cfg["pdf"]))
    print(
        f"[{lang}] built {cfg['pdf'].name}: {n_pages} pages "
        f"(refs start p.{refs_start_page}), overflows={overflows}"
    )
    if overflows:
        sys.exit(f"[{lang}] Margin overflow detected: {overflows}")


def main():
    args = sys.argv[1:]
    refs_only = "--refs-only" in args
    html_only = "--html-only" in args
    lang_arg = "ko"
    if "--lang" in args:
        idx = args.index("--lang")
        if idx + 1 >= len(args):
            sys.exit("Missing argument after --lang (use ko, en, or all)")
        lang_arg = args[idx + 1]
    if lang_arg == "all":
        langs = ["ko", "en"]
    elif lang_arg in LANG_CONFIG:
        langs = [lang_arg]
    else:
        sys.exit(f"Unknown --lang value: {lang_arg}")
    for lang in langs:
        build_lang(lang, refs_only=refs_only, html_only=html_only)


if __name__ == "__main__":
    main()
