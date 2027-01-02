"""Fail closed on shape, types, inventory and axioms; Lean has checked the terms."""
import re, sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
inventory=[s.split('\t') for s in (HERE/'declarations.tsv').read_text().splitlines()]
names=[entry[-1] for entry in inventory]
allowed={'propext','Classical.choice','Quot.sound'}
target='SimpleTwoSided.simple_two_sided'

def need(ok, err):
    if not ok:
        raise ValueError(str(err))

def check(txt):
    need(len(names)==len(set(names)) and target in names,'duplicate or missing declaration')
    need(not any(x in txt for x in ['warning:', 'error:', '⋯', 'sorryAx', 'admit', '<unknown>']), 'diagnostic/placeholder')
    chunks = re.split(r"(?=^@?SimpleTwoSided\.)", txt, flags=re.M)
    need(not chunks[0].strip() and len(chunks)-1==len(names), ('coverage',len(chunks)-1))
    used=set()
    for name,chunk in zip(names,chunks[1:],strict=True):
        head=re.match(r"^@?"+re.escape(name)+r"(?:\.\{[A-Za-z_0-9, ]+\})? : ",chunk)
        need(head, ('identity or order',name))
        items=chunk[head.end():].split("\n'"+name+"' ")
        need(len(items)==2 and items[0].strip(),('type',name))
        typ,report=items
        need(all(not ln or ln.startswith(' ') for ln in typ.splitlines()[1:]), ('unexpected line',name))
        if name==target:
            need(typ.strip()=='SimpleTwoSided.Claim', ('weakened theorem',typ))
        report=report.strip()
        if report=='does not depend on any axioms': continue
        m=re.fullmatch(r'depends on axioms:\s*\[([^][]*)\]',report,flags=re.S)
        need(m,('incomplete axioms',name,report[:90]))
        axioms=[re.sub(r'\.\{u\}$','',x.strip()) for x in m[1].split(',')]
        need(len(axioms)==len(set(axioms)) and set(axioms)<=allowed,('new axiom',name,axioms))
        used.update(axioms)
    return len(names), sorted(used)

def controls(txt):
    wrapped=txt.replace('propext, Classical.choice.{u}, Quot.sound.{u}', 'propext,\n  Classical.choice.{u},\n  Quot.sound.{u}',1)
    need(wrapped!=txt and check(wrapped)==check(txt),'line wrapping')
    print('PASS positive control: multiline axiom array')
    neg={
        'extra axiom':wrapped.replace('Quot.sound.{u}','malformed_axiom',1),
        'proof placeholder':wrapped.replace('Quot.sound.{u}','sorryAx',1),
        'missing bracket':txt.replace(']', '',1),
        'duplicate':txt+txt.splitlines()[0]+'\n',
        'truncated':txt[:txt.rfind('\n'+target+' : ')],
        'wrong type':txt.replace(target+' : SimpleTwoSided.Claim',target+' : False → SimpleTwoSided.Claim'),
        'wrong order':txt.replace("SimpleTwoSided.P : Type","SimpleTwoSided.t : Type",1),
        'extra diagnostic':txt+'warning: incomplete\n'}
    for k,v in neg.items():
        need(v!=txt,(k,'mutation not applied'))
        try: check(v)
        except ValueError: print('PASS rejected',k)
        else: raise ValueError('accepted '+k)

if __name__=='__main__':
    data=Path(sys.argv[1]).read_text()
    print('PASS exact #check and #print axioms',check(data))
    if '--controls' in sys.argv[2:]: controls(data)
