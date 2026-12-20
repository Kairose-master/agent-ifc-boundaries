"""Build references and typeset a local, self-contained HTML print source and PDF."""
from html import escape
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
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
pages = [section(part.strip()) for part in paper.split("<!-- sheet -->")]
nbody = len(pages)
for i in range(0,len(sources),12):
    chunk = sources[i:i+12]
    content = '<h1>참고문헌 <span class="range">'+chunk[0]["id"]+" &nbsp;–&nbsp; "+chunk[-1]["id"]+'</span></h1>'
    content += '<p class="refnote">각 항목은 확인한 원문으로 연결된다. 문헌별 근거와 적용 한계는 sources.jsonl에 수록했다.</p>'
    def ref(s):
        return (f'<a class="entry" href="{escape(s["url"])}"><b>{s["id"]}</b><div>{escape(s["author"].rstrip("."))}. '
                f'<strong>{escape(s["title"])}</strong>. <span>{escape(s["venue"])}.</span></div></a>')
    pages.append(content+"<div class='refs'>"+"".join(map(ref,chunk))+"</div>")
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
html = '<!doctype html><html lang="ko"><meta charset="utf-8"><title>다중 주체 LLM 에이전트의 정보 흐름 통제</title><style>'
html += (D/"print.css").read_text()+"</style><body>"+''.join(wrap(i,x) for i,x in enumerate(pages))+'</body></html>'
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
if len(doc.pages) != len(pages) or errors:
    sys.exit(f"Check layout. Expected {len(pages)} pages, got {len(doc.pages)}. Overfull {errors}")
