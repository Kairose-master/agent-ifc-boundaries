"""Build references and typeset a local, self-contained HTML print source and PDF."""
from html import escape
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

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
            if re.match(r"<pre\b", part): in_pre += 1
            elif re.match(r"</pre\b", part): in_pre -= 1
            continue
        if in_pre or not part:
            continue
        parts[i] = _JOIN.sub("\u2060", part)
    return "".join(parts)

# Presentation-only math typesetting for the plain-text formula blocks.
# ASCII scripts such as C_session, max_x, h_(i-1), 2^P and V_v^G become
# real subscripts/superscripts. snake_case identifiers (tool_version,
# visible_prompt, MODEL_GEN) and all Rust listings are left untouched.
SCRIPT_WORDS = {"max", "min", "Sign"}
def _script(kind, body):
    return f'<{kind} class="m">{escape(body)}</{kind}>'
def mathify(code):
    out, i, n = [], 0, len(code)
    while i < n:
        ch = code[i]
        if ch == "_" and out:
            m = re.search(r"[A-Za-z]+", code[:i][::-1])
            word = m.group()[::-1] if m and code[i-1].isalpha() else ""
            rest = code[i+1:]
            mm = re.match(r"\(([^()]*)\)|\{([^{}]*)\}|([A-Za-z0-9]+)", rest)
            body0 = next((g for g in mm.groups() if g is not None), "") if mm else ""
            if mm and (len(word) == 1 or (word in SCRIPT_WORDS and len(body0) == 1)):
                body = next(g for g in mm.groups() if g is not None)
                out.append(_script("sub", body)); i += 1 + len(mm.group()); continue
        if ch == "^" and i > 0 and (code[i-1].isalnum()):
            mm = re.match(r"[A-Za-z0-9]+", code[i+1:])
            if mm:
                out.append(_script("sup", mm.group())); i += 1 + len(mm.group()); continue
        out.append(escape(ch)); i += 1
    return "".join(out)
def typeset_blocks(fragment):
    def repl(m):
        cls, body = m.group(1), m.group(2)
        raw = html_unescape(body)
        if cls == "text":
            return f'<pre class="text formula"><code>{mathify(raw)}</code></pre>'
        return m.group(0)
    return re.sub(r'<pre class="(\w+)"><code>(.*?)</code></pre>', repl, fragment, flags=re.S)
from html import unescape as html_unescape
D = ROOT/"paper"
sources = [json.loads(s) for s in (ROOT/"agents/sources.jsonl").read_text().splitlines()]
def bib_escape(t):
    return t.replace('&',r'\&').replace('%',r'\%').replace('_',r'\_')
def bib(s):
    year = re.search(r'\b(?:19|20)\d\d\b',s['venue'])
    name = s['author'].replace(' et al.', ' and others').replace(', A. C. Myers and', ' and A. C. Myers and')
    if s["kind"] not in ("paper","preprint","design") and name not in ["M. Featonby"]:
        name = "{"+name+"}"
    return ("@misc{"+s['id']+",\n  author = {"+bib_escape(name)+"},\n  title = {{"+bib_escape(s["title"])+"}},\n"
          + ("  year = {"+year.group()+"},\n" if year else "")
          + "  howpublished = {"+bib_escape(s["venue"])+"},\n  url = {"+s["url"]+"},\n"
          + "  note = {Accessed "+s["accessed"]+"}\n}\n")
(D/"references.bib").write_text("\n".join(map(bib,sources)),encoding="utf-8")
p = D/"manuscript.ko.md"
paper = p.read_text(encoding="utf-8").split("<!-- bibliography -->")[0].strip()
references = "\n".join(f"[{s['id']}]: {s['url']}" for s in sources)
mdrefs = "\n\n".join(f"**[{s['id']}]** {s['author'].rstrip('.')}. {s['title']}. {s['venue']}." for s in sources)
p.write_text(paper+"\n\n<!-- bibliography -->\n\n# 참고문헌\n\n"+mdrefs+"\n\n"+references+"\n",encoding="utf-8")
if "--refs-only" in sys.argv:
    sys.exit(0)

def section(md):
    # Stable source links in the PDF. Markdown uses reference-style links.
    md = re.sub(r'\[(S\d+)\]',lambda m:'['+m[1]+']('+index[m[1]]+')',md)
    return subprocess.check_output(["pandoc","-f","gfm-smart","-t","html5","--wrap=none","--no-highlight"],
                                      input=md,text=True)
index = {s["id"]:s["url"] for s in sources}
pages = [typeset_blocks(section(part.strip())) for part in paper.split("<!-- sheet -->")]
nbody = len(pages)
for i in range(0,len(sources),12):
    chunk = sources[i:i+12]
    content = '<h1>참고문헌 <span class="range">'+chunk[0]["id"]+" &nbsp;–&nbsp; "+chunk[-1]["id"]+'</span></h1>'
    content += '<p class="refnote">각 항목은 확인한 원문으로 연결된다. 문헌별 근거와 적용 한계는 sources.jsonl에 수록했다.</p>'
    def ref(s):
        return (f'<a class="entry" href="{escape(s["url"])}"><b>{s["id"]}</b><div>{escape(s["author"].rstrip("."))}. '
                f'<strong>{escape(s["title"])}</strong>. <span>{escape(s["venue"])}.</span></div></a>')
    pages.append(content+"<div class='refs'>"+"".join(map(ref,chunk))+"</div>")

# Contents page (inserted after the title sheet). Printed page numbers:
# title = 1, contents = 2, first body sheet = 3.
sheets_md = [part.strip() for part in paper.split("<!-- sheet -->")]
def toc_html():
    chapters = []   # [ [num, title, page], [ (num, title, page), ... ] ]
    for si, md in enumerate(sheets_md):
        if si == 0:
            continue
        pageno = si + 2
        for line in md.splitlines():
            m1 = re.match(r"# (\S+)\u3000(.+)$", line)
            m2 = re.match(r"## (\d+\.\d+)\u3000(.+)$", line)
            if m1:
                num, title = m1.group(1), m1.group(2).strip()
                if "." not in num:
                    chapters.append([[num, title, pageno], []])
                else:
                    chapters[-1][1].append((num, title, pageno))
            elif m2:
                chapters[-1][1].append((m2.group(1), m2.group(2).strip(), pageno))
    def entry(num, title, pageno, cls):
        return (f'<div class="e {cls}"><span class="num">{escape(num)}</span><span class="t">{escape(title)}</span>'
                f'<span class="dots"></span><span class="pg">{pageno:02d}</span></div>')
    out = ['<h1 id="toc">\ucc28\ub840</h1>', '<div class="toccols">']
    for (num, title, pageno), subs in chapters:
        out.append('<div class="chap">' + entry(num, title, pageno, "top"))
        for e in subs:
            out.append(entry(*e, "sub"))
        out.append('</div>')
    ref_page = len(sheets_md) + 2
    out.append('<div class="chap refs-entry"><div class="e top"><span class="num"></span><span class="t">\ucc38\uace0\ubb38\ud5cc</span>'
               f'<span class="dots"></span><span class="pg">{ref_page:02d}</span></div></div>')
    out.append('</div>')
    return "".join(out)

def wrap(i,content):
    labels = ["RESEARCH ARTICLE","INTRODUCTION","SECURITY MODEL","APPROVAL","APPROVAL","APPROVAL",
              "GENERATION","GENERATION","GENERATION","PROVENANCE","PROVENANCE","EXECUTION","EXECUTION",
              "EXECUTION","ANALYSIS","RATTLE","EVALUATION","MESSAGING","RELATED WORK",
              "ARCHITECTURE","OBSERVATION MODEL","DECODABILITY","PLANNING","PROTOCOL",
              "CONCURRENCY","ANALYSIS","JOINT EVALUATION","COUNTING ARGUMENT","RATTLE",
              "PARTITION SAFETY","OFFLINE ALLOCATION","PLACEMENT CENSUS",
              "PROTOCOL MODEL","COUNTEREXAMPLES","PROCESS FAILURES","TIMING SIDE-CHANNEL","DISCUSSION"]
    assert len(labels)==nbody
    label = labels[i] if i<len(labels) else 'REFERENCES'
    return (f'<article class="p{i+1} {"ref" if i>=nbody else ""}">'
            f'<header><b>IFC&nbsp; / &nbsp;DIFC</b><span>AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; {label}</span></header>'
            f'<main>{content}</main>'
            f'<footer><span>다중 주체 LLM 에이전트의 정보 흐름 통제 &nbsp; · &nbsp; 2026.12</span>'
            f'<b>{i+1:02d} &nbsp; / &nbsp; {len(pages):02d}</b></footer></article>')
out = ROOT/"tmp"
out.mkdir(exist_ok=True)
ordered = []  # (original index for label/class, html, override label)
for i, x in enumerate(pages):
    ordered.append((i, x, None))
    if i == 0:
        ordered.append((None, toc_html(), "CONTENTS"))
total = len(ordered)
html_parts = []
for k, (oi, content, lab) in enumerate(ordered):
    if oi is None:
        frag = wrap(1, content).replace('<article class="p2 ">', '<article class="toc">', 1)
        frag = frag.replace("AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; INTRODUCTION<", "AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; CONTENTS<", 1)
    else:
        frag = wrap(oi, content)
    frag = re.sub(r'<b>\d\d &nbsp; / &nbsp; \d\d</b>', f'<b>{k+1:02d} &nbsp; / &nbsp; {total:02d}</b>', frag, count=1)
    html_parts.append(frag)
html = '<!doctype html><html lang="ko"><meta charset="utf-8"><title>다중 주체 LLM 에이전트의 정보 흐름 통제</title><style>'
html += (D/"print.css").read_text()+"</style><body>"+keep_korean_words(''.join(html_parts))+'</body></html>'
source = out/"print.html"
source.write_text(html)
if '--html-only' in sys.argv:
    sys.exit(0)
from weasyprint import HTML
doc = HTML(filename=str(source)).render()
errors = []
for i, page in enumerate(doc.pages, 1):
    blocks = [b for b in page._page_box.descendants() if b.element_tag == "main" and b.__class__.__name__=="BlockBox"]
    for b in blocks:
        end = (b.position_y + b.height) * 25.4 / 96
        print(f"page {i:02} end {end:.1f} mm")
        if end > 276:
            errors.append(i)
doc.write_pdf(str(D/"agent-ifc-boundaries.pdf"))
if len(doc.pages) != total or errors:
    sys.exit(f"Check layout. Expected {total} pages, got {len(doc.pages)}. Overfull {errors}")
