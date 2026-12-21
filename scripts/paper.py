"""Build references and typeset local, self-contained HTML print sources and PDFs."""
from html import escape, unescape as html_unescape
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
            if re.match(r"<pre\b", part):
                in_pre += 1
            elif re.match(r"</pre\b", part):
                in_pre -= 1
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
        cls, body = m.group(1), m.group(2)
        raw = html_unescape(body)
        if cls == "text":
            return f'<pre class="text formula"><code>{mathify(raw)}</code></pre>'
        return m.group(0)

    return re.sub(r'<pre class="(\w+)"><code>(.*?)</code></pre>', repl, fragment, flags=re.S)


D = ROOT / "paper"
sources = [json.loads(s) for s in (ROOT / "agents/sources.jsonl").read_text().splitlines()]
index = {s["id"]: s["url"] for s in sources}


def bib_escape(t):
    return t.replace("&", r"\&").replace("%", r"\%").replace("_", r"\_")


def bib(s):
    year = re.search(r"\b(?:19|20)\d\d\b", s["venue"])
    name = s["author"].replace(" et al.", " and others").replace(", A. C. Myers and", " and A. C. Myers and")
    if s["kind"] not in ("paper", "preprint", "design") and name not in ["M. Featonby"]:
        name = "{" + name + "}"
    return (
        "@misc{" + s["id"] + ",\n  author = {" + bib_escape(name) + "},\n  title = {{" + bib_escape(s["title"]) + "}},\n"
        + ("  year = {" + year.group() + "},\n" if year else "")
        + "  howpublished = {" + bib_escape(s["venue"]) + "},\n  url = {" + s["url"] + "},\n"
        + "  note = {Accessed " + s["accessed"] + "}\n}\n"
    )


(D / "references.bib").write_text("\n".join(map(bib, sources)), encoding="utf-8")

LABELS = [
    "RESEARCH ARTICLE", "INTRODUCTION", "SECURITY MODEL", "APPROVAL", "APPROVAL", "APPROVAL",
    "GENERATION", "GENERATION", "GENERATION", "PROVENANCE", "PROVENANCE", "EXECUTION", "EXECUTION",
    "EXECUTION", "ANALYSIS", "RATTLE", "EVALUATION", "MESSAGING", "RELATED WORK",
    "ARCHITECTURE", "OBSERVATION MODEL", "DECODABILITY", "PLANNING", "PROTOCOL",
    "CONCURRENCY", "ANALYSIS", "JOINT EVALUATION", "COUNTING ARGUMENT", "RATTLE",
    "PARTITION SAFETY", "OFFLINE ALLOCATION", "PLACEMENT CENSUS",
    "PROTOCOL MODEL", "COUNTEREXAMPLES", "PROCESS FAILURES", "TIMING SIDE-CHANNEL", "HANDOFF TOPOLOGY", "REAL-LLM RESULTS", "REAL-LLM RESULTS", "REAL-LLM RESULTS", "REAL-LLM RESULTS", "CROSS-HOP REVOCATION", "FEDERATED EPOCH", "GOSSIP ECLIPSE", "CLOCK-SKEW LEASE", "BYZANTINE QUORUM CLOCK", "EQUIVOCATION QUORUM CLOCK", "RECONFIGURABLE QUORUM CLOCK", "CHAINED HANDOFF LIGHT CLIENT", "WEAK-SUBJECTIVITY CHECKPOINT", "ADAPTIVE CHECKPOINT HORIZON", "CHECKPOINT ADVANCE", "MULTI-SHARD COMPACTION", "CROSS-MODEL GENERALIZATION", "CROSS-MODEL GENERALIZATION", "DISCUSSION",
]

LANG_CONFIG = {
    "ko": {
        "manuscript": D / "manuscript.ko.md",
        "pdf": D / "agent-ifc-boundaries.pdf",
        "html": ROOT / "tmp" / "print.html",
        "title": "다중 주체 LLM 에이전트의 정보 흐름 통제",
        "footer": "다중 주체 LLM 에이전트의 정보 흐름 통제 &nbsp; · &nbsp; 2026.12",
        "toc_heading": "차례",
        "refs_heading": "참고문헌",
        "refs_note": "각 항목은 확인한 원문으로 연결된다. 문헌별 근거와 적용 한계는 sources.jsonl에 수록했다.",
        "join_ko": True,
    },
    "en": {
        "manuscript": D / "manuscript.en.md",
        "pdf": D / "agent-ifc-boundaries.en.pdf",
        "html": ROOT / "tmp" / "print.en.html",
        "title": "Enforcing Information Flow in Multi-Principal LLM Agents",
        "footer": "Enforcing Information Flow in Multi-Principal LLM Agents &nbsp; · &nbsp; Dec 2026",
        "toc_heading": "Contents",
        "refs_heading": "References",
        "refs_note": "Each entry links to the verified primary source. Per-source evidence and applicability limits are recorded in sources.jsonl.",
        "join_ko": False,
    },
}


def section(md):
    # Stable source links in the PDF. Markdown uses reference-style links.
    md = re.sub(r"\[(S\d+)\]", lambda m: "[" + m[1] + "](" + index[m[1]] + ")", md)
    # CommonMark treats "**...race)**이" as literal asterisks because the closing
    # "**" is not right-flanking before a Hangul syllable. Insert an invisible
    # HTML comment so the emphasis closes; the manuscript itself is untouched.
    # (H-48, 6b0cd94: "**, **서브밀리초 ..." made the old pattern pair a closing
    # "**" with the next opening "**"; require the span to end in a non-separator.)
    md = re.sub(r"(\*\*[^*\n]+?[^\s*,;:]\*\*)(?=[\uac00-\ud7a3])", r"\1<!-- -->", md)
    # H-28 T10.3 (added upstream in a1c68a5) puts absolute-value bars inside a code
    # span in a table cell. GFM splits the cell at those bars and drops the rest of
    # the cell. Escape bars that sit inside code spans on table rows before parsing;
    # the manuscript itself is untouched.
    def _escape_code_pipes(line):
        if not line.lstrip().startswith("|"):
            return line
        parts = line.split(chr(96))
        for k in range(1, len(parts), 2):
            parts[k] = parts[k].replace("|", "\\|")
        return chr(96).join(parts)

    md = "\n".join(_escape_code_pipes(l) for l in md.split("\n"))
    return subprocess.check_output(
        ["pandoc", "-f", "gfm-smart", "-t", "html5", "--wrap=none", "--no-highlight"],
        input=md,
        text=True,
    )


def build_lang(lang, refs_only=False, html_only=False):
    cfg = LANG_CONFIG[lang]
    p = cfg["manuscript"]
    paper = p.read_text(encoding="utf-8").split("<!-- bibliography -->")[0].strip()
    references = "\n".join(f"[{s['id']}]: {s['url']}" for s in sources)
    mdrefs = "\n\n".join(
        f"**[{s['id']}]** {s['author'].rstrip('.')}. {s['title']}. {s['venue']}." for s in sources
    )
    p.write_text(
        paper + f"\n\n<!-- bibliography -->\n\n# {cfg['refs_heading']}\n\n" + mdrefs + "\n\n" + references + "\n",
        encoding="utf-8",
    )
    if refs_only:
        return

    # §14.6 (added upstream in 037db23) is too long for one sheet: it is split for
    # layout only, before its ablation subsection, without touching the manuscript.
    sheets_src = []
    for part in paper.split("<!-- sheet -->"):
        part = part.strip()
        m = re.match(r"# 14\.6(?:\u3000|\s)", part)
        split_at = None
        if m:
            for marker in ("\n## 절제 실험 A1–A5", "\n## Ablation A1–A5"):
                if marker in part:
                    split_at = part.index(marker)
                    break
            assert split_at is not None, "§14.6 split marker not found"
        if split_at is None:
            sheets_src.append(part)
        else:
            sheets_src.append(part[:split_at].strip())
            sheets_src.append(part[split_at:].strip())
    # H-13 (added upstream in 58edb14) follows the end of §14.6 on the same
    # manuscript sheet; it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h13 = None
        for marker in ("\n## 교차 홉 회수 경합", "\n## Cross-Hop Revocation Race"):
            if marker in part:
                h13 = part.index(marker)
                break
        if h13 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h13].strip())
            split_src.append(part[h13:].strip())
    sheets_src = split_src
    # H-24 (added upstream in 17d18a2) follows H-13 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h24 = None
        for marker in ("\n## 연합 릴레이 간 비잔틴", "\n## Byzantine / Split-Brain Epoch"):
            if marker in part:
                h24 = part.index(marker)
                break
        if h24 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h24].strip())
            split_src.append(part[h24:].strip())
    sheets_src = split_src
    # H-26 (added upstream in aefe058) follows H-24 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h26 = None
        for marker in ("\n## 적대적 가십 이클립스", "\n## Adversarial Gossip Eclipse"):
            if marker in part:
                h26 = part.index(marker)
                break
        if h26 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h26].strip())
            split_src.append(part[h26:].strip())
    sheets_src = split_src
    # H-28 (added upstream in a1c68a5) follows H-26 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h28 = None
        for marker in ("\n## 비동기 릴레이 환경의 시계 편차", "\n## Clock-Skew-Tolerant Bounded Leases"):
            if marker in part:
                h28 = part.index(marker)
                break
        if h28 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h28].strip())
            split_src.append(part[h28:].strip())
    sheets_src = split_src
    # H-32 (added upstream in d7a9265) follows H-28 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h32 = None
        for marker in ("\n## 중앙값 타임스탬프 정족수 집계", "\n## Median-Timestamp Quorum Aggregation"):
            if marker in part:
                h32 = part.index(marker)
                break
        if h32 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h32].strip())
            split_src.append(part[h32:].strip())
    sheets_src = split_src
    # H-34 (added upstream in bc28913) follows H-32 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h34 = None
        for marker in ("\n## 이중 발언 내성 서명 타임스탬프", "\n## Equivocation-Resistant Signed Timestamp"):
            if marker in part:
                h34 = part.index(marker)
                break
        if h34 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h34].strip())
            split_src.append(part[h34:].strip())
    sheets_src = split_src
    # H-39 (added upstream in 758373d) follows H-34 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h39 = None
        for marker in ("\n## 동적 서명자 집합 재구성", "\n## Dynamic Signer-Set Reconfiguration"):
            if marker in part:
                h39 = part.index(marker)
                break
        if h39 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h39].strip())
            split_src.append(part[h39:].strip())
    sheets_src = split_src
    # Multi-suite AML-001-AML-006 summary (added upstream in 0eb9496) follows the end
    # of the second §14.6 sheet and overflows it; it gets its own third §14.6 layout
    # sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        ms = None
        for marker in ("\n## 다중 스위트 실제 LLM 실측 요약", "\n## Multi-Suite Real-LLM Empirical Summary"):
            if marker in part:
                ms = part.index(marker)
                break
        if ms is None:
            split_src.append(part)
        else:
            split_src.append(part[:ms].strip())
            split_src.append(part[ms:].strip())
    sheets_src = split_src
    # H-40 (added upstream in fbc0c7b) follows H-39 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h40 = None
        for marker in ("\n## 다중 에포크 연쇄 인계 압축", "\n## Multi-Epoch Chained Handoff Compression"):
            if marker in part:
                h40 = part.index(marker)
                break
        if h40 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h40].strip())
            split_src.append(part[h40:].strip())
    sheets_src = split_src
    # Multi-suite AML-001-AML-014 summary (expanded upstream in 7ab78ba): the
    # 14-row table plus the closing paragraph overflow the third §14.6 sheet, so
    # the table is split after the AML-007 row at build time; the fourth §14.6
    # layout sheet repeats the table header and carries AML-008-AML-014 plus the
    # closing paragraph. The manuscript is untouched.
    split_src = []
    for part in sheets_src:
        cp = None
        if part.startswith(("## 다중 스위트 실제 LLM 실측 요약", "## Multi-Suite Real-LLM Empirical Summary")):
            lines = part.split("\n")
            hdr = [k for k, l in enumerate(lines) if l.startswith("|") and "AML-" not in l]
            row8 = [k for k, l in enumerate(lines) if l.startswith("| AML-009 ")]
            assert len(hdr) >= 2 and len(row8) == 1, "multi-suite table split point not found"
            head = "\n".join(lines[: row8[0]]).strip()
            tail = "\n".join(lines[hdr[0] : hdr[0] + 2] + lines[row8[0] :]).strip()
            cp = True
        if cp is None:
            split_src.append(part)
        else:
            split_src.append(head)
            split_src.append(tail)
    sheets_src = split_src
    # AML-016 (added upstream in 6824f40) makes the continuation sheet 9 rows
    # (EN) against 7 rows on the first multi-suite sheet, so the split moves one
    # row later, after the AML-008 row: 8 + 8 rows (EN) / 8 + 7 rows (KO, whose
    # table has no AML-016 row upstream). Layout only; manuscript untouched.
    # H-44 (added upstream in a66ed60) follows H-40 on the same manuscript sheet;
    # it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h44 = None
        for marker in ("\n## 약주관성 체크포인트 지평선", "\n## Weak-Subjectivity Checkpoint Horizons"):
            if marker in part:
                h44 = part.index(marker)
                break
        if h44 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h44].strip())
            split_src.append(part[h44:].strip())
    sheets_src = split_src
    # H-46 (added upstream in 6824f40) is a ### subsection following H-44 on the
    # same manuscript sheet; it gets its own layout sheet, without touching the
    # manuscript.
    split_src = []
    for part in sheets_src:
        h46 = None
        for marker in ("\n### 이질적 서명자 이탈", "\n### Adaptive Weak-Subjectivity Horizon Calibration"):
            if marker in part:
                h46 = part.index(marker)
                break
        if h46 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h46].strip())
            split_src.append(part[h46:].strip())
    sheets_src = split_src
    # H-52 multi-shard checkpoint advance (added upstream in f9f7add, section 14.13)
    # follows H-49 on the same manuscript sheet, before H-48; it gets its own
    # layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h52 = None
        for marker in ("\n## 14.13 ", "\n## 14.13\u3000"):
            if marker in part:
                h52 = part.index(marker)
                break
        if h52 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h52].strip())
            split_src.append(part[h52:].strip())
    sheets_src = split_src
    # H-48 cross-family multi-model generalization (added upstream in 6b0cd94)
    # follows H-49 (added upstream in 6fa7966, its own manuscript sheet) without a
    # blank line; it gets its own layout sheet, without touching the manuscript.
    split_src = []
    for part in sheets_src:
        h48 = None
        for marker in ("\n## 교차 모델 계열 다중 LLM 일반화", "\n## Cross-Family Multi-Model Real-LLM"):
            if marker in part:
                h48 = part.index(marker)
                break
        if h48 is None:
            split_src.append(part)
        else:
            split_src.append(part[:h48].strip())
            split_src.append(part[h48:].strip())
    sheets_src = split_src
    # H-48 sheet: heading + intro + 21-row eleven-column table + long closing
    # paragraph do not fit on one sheet, so the table is split at build time after
    # the AML-005 group (after the AML-007 qwen2.5:3b row): 12 + 9 rows. The
    # continuation sheet repeats the table header. Manuscript untouched.
    split_src = []
    h48_done = False
    for part in sheets_src:
        if not h48_done and part.startswith(("## 교차 모델 계열 다중 LLM 일반화", "## Cross-Family Multi-Model Real-LLM")):
            lines = part.split("\n")
            hdr = [k for k, l in enumerate(lines) if l.startswith("|") and "AML-" not in l]
            row = [k for k, l in enumerate(lines) if l.startswith("| AML-007 ") and "qwen2.5:3b" in l]
            assert len(hdr) >= 2 and len(row) == 1, "H-48 table split point not found"
            head = "\n".join(lines[: row[0] + 1]).strip()
            tail = "\n".join(lines[hdr[0] : hdr[0] + 2] + lines[row[0] + 1 :]).strip()
            split_src.append(head)
            split_src.append(tail)
            h48_done = True
        else:
            split_src.append(part)
    sheets_src = split_src
    pages = [typeset_blocks(section(part)) for part in sheets_src]

    def wrap_latency_header(fragment):
        # Presentation only: let the long last-column header break before "p99".
        return fragment.replace("p95 / p99 (ms)", "p95 / <wbr>p99 (ms)")

    pages = [wrap_latency_header(x) for x in pages]
    def nowrap_utilret_header(fragment):
        # Presentation only: keep "(B3/B0)" of the UtilRet header on one line.
        return fragment.replace("UtilRet (B3/B0)", 'UtilRet <span class="nb">(B3/B0)</span>')

    pages = [nowrap_utilret_header(x) for x in pages]
    nbody = len(pages)
    assert len(LABELS) == nbody, f"[{lang}] Expected {len(LABELS)} sheets, got {nbody}"

    for i in range(0, len(sources), 12):
        chunk = sources[i : i + 12]
        content = f'<h1>{cfg["refs_heading"]} <span class="range">' + chunk[0]["id"] + " &nbsp;–&nbsp; " + chunk[-1]["id"] + "</span></h1>"
        content += f'<p class="refnote">{cfg["refs_note"]}</p>'

        def ref(s):
            return (
                f'<a class="entry" href="{escape(s["url"])}"><b>{s["id"]}</b><div>{escape(s["author"].rstrip("."))}. '
                f'<strong>{escape(s["title"])}</strong>. <span>{escape(s["venue"])}.</span></div></a>'
            )

        pages.append(content + "<div class='refs'>" + "".join(map(ref, chunk)) + "</div>")

    # Contents page (inserted after the title sheet). Printed page numbers:
    # title = 1, contents = 2, first body sheet = 3.
    sheets_md = sheets_src

    def toc_html():
        chapters = []  # [ [num, title, page], [ (num, title, page), ... ] ]
        for si, md in enumerate(sheets_md):
            if si == 0:
                continue
            pageno = si + 2
            for line in md.splitlines():
                m1 = re.match(r"# (\d+(?:\.\d+)?)(?:\u3000|\s+)(.+)$", line)
                m2 = re.match(r"## (\d+\.\d+)(?:\u3000|\s+)(.+)$", line)
                if m1:
                    num, title = m1.group(1), m1.group(2).strip()
                    if "." not in num:
                        chapters.append([[num, title, pageno], []])
                    else:
                        chapters[-1][1].append((num, title, pageno))
                elif m2:
                    chapters[-1][1].append((m2.group(1), m2.group(2).strip(), pageno))
                elif line.startswith(("## 교차 홉 회수 경합", "## Cross-Hop Revocation Race")):
                    # Unnumbered H-13 subsection: listed under chapter 14 with its tag.
                    h13_title = re.sub(r"\s*\(H-13,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-13", h13_title, pageno))
                elif line.startswith(("## 연합 릴레이 간 비잔틴", "## Byzantine / Split-Brain Epoch")):
                    # Unnumbered H-24 subsection: listed under chapter 14 with its tag.
                    h24_title = re.sub(r"\s*\(H-24,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-24", h24_title, pageno))
                elif line.startswith(("## 적대적 가십 이클립스", "## Adversarial Gossip Eclipse")):
                    # Unnumbered H-26 subsection: listed under chapter 14 with its tag.
                    h26_title = re.sub(r"\s*\(H-26,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-26", h26_title, pageno))
                elif line.startswith(("## 비동기 릴레이 환경의 시계 편차", "## Clock-Skew-Tolerant Bounded Leases")):
                    # Unnumbered H-28 subsection: listed under chapter 14 with its tag.
                    h28_title = re.sub(r"\s*\(H-28,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-28", h28_title, pageno))
                elif line.startswith(("## 중앙값 타임스탬프 정족수 집계", "## Median-Timestamp Quorum Aggregation")):
                    # Unnumbered H-32 subsection: listed under chapter 14 with its tag.
                    h32_title = re.sub(r"\s*\(H-32,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-32", h32_title, pageno))
                elif line.startswith(("## 이중 발언 내성 서명 타임스탬프", "## Equivocation-Resistant Signed Timestamp")):
                    # Unnumbered H-34 subsection: listed under chapter 14 with its tag.
                    h34_title = re.sub(r"\s*\(H-34,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-34", h34_title, pageno))
                elif line.startswith(("## 동적 서명자 집합 재구성", "## Dynamic Signer-Set Reconfiguration")):
                    # Unnumbered H-39 subsection: listed under chapter 14 with its tag.
                    h39_title = re.sub(r"\s*\(H-39,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-39", h39_title, pageno))
                elif line.startswith(("## 다중 에포크 연쇄 인계 압축", "## Multi-Epoch Chained Handoff Compression")):
                    # Unnumbered H-40 subsection: listed under chapter 14 with its tag.
                    h40_title = re.sub(r"\s*\(H-40,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-40", h40_title, pageno))
                elif line.startswith(("### 이질적 서명자 이탈", "### Adaptive Weak-Subjectivity Horizon Calibration")):
                    # Unnumbered H-46 subsection (### in the manuscript): listed under chapter 14 with its tag.
                    h46_title = re.sub(r"\s*\(H-46[^)]*\)\s*$", "", line[4:].strip())
                    chapters[-1][1].append(("H-46", h46_title, pageno))
                elif line.startswith(("## 교차 모델 계열 다중 LLM 일반화", "## Cross-Family Multi-Model Real-LLM")):
                    # Unnumbered H-48 subsection: listed under chapter 14 with its tag.
                    h48_title = re.sub(r"\s*\(H-48[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-48", h48_title, pageno))
                elif line.startswith(("## 약주관성 체크포인트 지평선", "## Weak-Subjectivity Checkpoint Horizons")):
                    # Unnumbered H-44 subsection: listed under chapter 14 with its tag.
                    h44_title = re.sub(r"\s*\(H-44,[^)]*\)\s*$", "", line[3:].strip())
                    chapters[-1][1].append(("H-44", h44_title, pageno))

        def entry(num, title, pageno, cls):
            return (
                f'<div class="e {cls}"><span class="num">{escape(num)}</span><span class="t">{escape(title)}</span>'
                f'<span class="dots"></span><span class="pg">{pageno:02d}</span></div>'
            )

        out = [f'<h1 id="toc">{escape(cfg["toc_heading"])}</h1>', '<div class="toccols">']
        for (num, title, pageno), subs in chapters:
            out.append('<div class="chap">' + entry(num, title, pageno, "top"))
            for e in subs:
                out.append(entry(*e, "sub"))
            out.append("</div>")
        ref_page = len(sheets_md) + 2
        out.append(
            f'<div class="chap refs-entry"><div class="e top"><span class="num"></span><span class="t">{escape(cfg["refs_heading"])}</span>'
            f'<span class="dots"></span><span class="pg">{ref_page:02d}</span></div></div>'
        )
        out.append("</div>")
        return "".join(out)

    def wrap(i, content):
        label = LABELS[i] if i < len(LABELS) else "REFERENCES"
        return (
            f'<article class="p{i+1} {"ref" if i>=nbody else ""}">'
            f'<header><b>IFC&nbsp; / &nbsp;DIFC</b><span>AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; {label}</span></header>'
            f"<main>{content}</main>"
            f'<footer><span>{cfg["footer"]}</span>'
            f"<b>{i+1:02d} &nbsp; / &nbsp; {len(pages):02d}</b></footer></article>"
        )

    out_dir = ROOT / "tmp"
    out_dir.mkdir(exist_ok=True)
    ordered = []
    for i, x in enumerate(pages):
        ordered.append((i, x, None))
        if i == 0:
            ordered.append((None, toc_html(), "CONTENTS"))
    total = len(ordered)
    html_parts = []
    for k, (oi, content, lab) in enumerate(ordered):
        if oi is None:
            frag = wrap(1, content).replace('<article class="p2 ">', '<article class="toc">', 1)
            frag = frag.replace(
                "AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; INTRODUCTION<",
                "AGENT SECURITY &nbsp; &nbsp;·&nbsp; &nbsp; CONTENTS<",
                1,
            )
        else:
            frag = wrap(oi, content)
        frag = re.sub(r"<b>\d\d &nbsp; / &nbsp; \d\d</b>", f"<b>{k+1:02d} &nbsp; / &nbsp; {total:02d}</b>", frag, count=1)
        html_parts.append(frag)

    body_html = "".join(html_parts)
    if cfg["join_ko"]:
        body_html = keep_korean_words(body_html)

    html = (
        f'<!doctype html><html lang="{lang}"><meta charset="utf-8">'
        f'<title>{escape(cfg["title"])}</title><style>'
        + (D / "print.css").read_text(encoding="utf-8")
        + "</style><body>"
        + body_html
        + "</body></html>"
    )
    source = cfg["html"]
    source.write_text(html, encoding="utf-8")
    if html_only:
        return

    from weasyprint import HTML

    doc = HTML(filename=str(source)).render()
    errors = []
    for i, page in enumerate(doc.pages, 1):
        blocks = [
            b for b in page._page_box.descendants() if b.element_tag == "main" and b.__class__.__name__ == "BlockBox"
        ]
        for b in blocks:
            end = (b.position_y + b.height) * 25.4 / 96
            print(f"[{lang}] page {i:02} end {end:.1f} mm")
            if end > 276:
                errors.append(i)
    doc.write_pdf(str(cfg["pdf"]))
    if len(doc.pages) != total or errors:
        sys.exit(f"[{lang}] Check layout. Expected {total} pages, got {len(doc.pages)}. Overfull {errors}")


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
