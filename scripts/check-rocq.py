#!/usr/bin/env python3
"""Contrôle des preuves Rocq pour les scripts de compilation (code 0 si tout est conforme, 1 sinon).

  check-rocq.py sources F.v...            aucun Admitted, admit, give_up, axiome déclaré (Axiom, Parameter, Conjecture..., ou
                                          Variable, Hypothesis, Context hors d'une section), ni vérification désactivée ;
                                          commentaires et chaînes sont ignorés.
                                          Load (fichier non contrôlé) et Set Definitional UIP sont refusés aussi.
  check-rocq.py sortie F.v SORTIE [AXIOME...]
                                          SORTIE est la sortie standard de la compilation de F.v : autant de réponses que de
                                          commandes Print Assumptions dans F.v, et aucun axiome hors de la liste AXIOME.
"""
import re
import sys

ATTR = re.compile(r"^(?:[\s\-+*{}]|#\[[^\]]*\]|(?:Local|Global|Polymorphic|Monomorphic|Program|Time|Fail|Succeed|Instructions|Redirect|Timeout\s+\d+)\b)*")
AXIOM = re.compile(r"(Axioms?|Parameters?|Conjectures?|Symbols?|Primitive|Load|Declare\s+(?:Instance|Module))\b")
LOCAL = re.compile(r"(Variables?|Hypothes[ie]s|Context)\b")
HOLE = re.compile(r"\b(Admitted|admit|give_up|bypass_check)\b")   # cherché attributs compris
UNSAFE = re.compile(r"Unset\s+(Guard|Positivity|Universe)\s+Checking\b|Set\s+Type\s+In\s+Type\b|Set\s+Definitional\s+UIP\b|Admit\s+Obligations\b")


def strip(text):
    """Remplace commentaires (imbriqués) et chaînes par des blancs, en gardant les fins de ligne."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        c, two = text[i], text[i:i + 2]
        if string:
            string = c != '"'
        elif c == '"':
            string = True
        elif two == "(*":
            depth += 1
            out.append("  ")
            i += 2
            continue
        elif two == "*)" and depth:
            depth -= 1
            out.append("  ")
            i += 2
            continue
        elif not depth:
            out.append(c)
            i += 1
            continue
        out.append("\n" if c == "\n" else " ")
        i += 1
    return "".join(out)


def sentences(path):
    text = strip(open(path, encoding="utf-8").read())
    pos = 0
    for m in re.finditer(r"\.(?=\s|$)", text):
        raw = text[pos:m.start()]
        body = raw[ATTR.match(raw).end():]
        yield text.count("\n", 0, m.start() - len(body)) + 1, body, raw
        pos = m.end()
    yield text.count("\n") + 1, text[pos:], text[pos:]


def sources(paths):
    errors = []
    for path in paths:
        blocks = []
        for line, s, raw in sentences(path):
            m = re.match(r"(Section|Module(?:\s+Type)?|End)\s+(?:(?:Import|Export)\s+)?([\w']+)", s)
            if m and m[1] == "End":
                if blocks:
                    blocks.pop()
            elif m and (m[1] == "Section" or ":=" not in s):
                blocks.append(m[1])
            hit = AXIOM.match(s) or HOLE.search(raw) or UNSAFE.search(s) or ("Section" not in blocks and LOCAL.match(s))
            if hit:
                errors.append(f"{path}:{line} : {hit[0]}")
    return errors


def output(path, log, allowed):
    want = sum(bool(re.match(r"Print\s+Assumptions\b", s)) for _, s, _ in sentences(path))
    got, listing, errors = 0, False, []
    for line in open(log, encoding="utf-8", errors="replace").read().split("\n"):
        if line.startswith(("Closed under the global context", "Axioms:")):
            got += 1
            listing = line.startswith("Axioms:")
        elif listing and line and not line[0].isspace():
            name = re.split(r"[\s:]", line, maxsplit=1)[0]
            if name not in allowed or "relies on" in line or "assumed" in line:
                errors.append(f"{path} : axiome non prévu : {line}")
    if got != want:
        errors.append(f"{path} : {want} Print Assumptions, {got} réponses")
    return errors


if len(sys.argv) < 3 or sys.argv[1] not in ("sources", "sortie") or (sys.argv[1] == "sortie" and len(sys.argv) < 4):
    sys.exit(__doc__)
found = sources(sys.argv[2:]) if sys.argv[1] == "sources" else output(sys.argv[2], sys.argv[3], sys.argv[4:])
for e in found:
    print("REFUS", e)
sys.exit(1 if found else 0)
