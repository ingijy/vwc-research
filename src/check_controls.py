"""Reproduce published indices and compare both counting approaches on tractable graphs."""
import json,tempfile
from pathlib import Path
from construction import graph_edges,polynomial
from phase_polynomials import coefficients,failures
from verify_edges import run as audit

for a,b,expected_lc,expected_dips in [(122,206,[351],[]),(125,204,[372,373,374],[374])]:
    vec=coefficients({4:a},b)
    assert polynomial({'c':4,'a':a,'b':b,'modules':[]})==vec
    lc,dips=failures(vec)
    assert lc==expected_lc and dips==expected_dips
    print('McBee controls',a,4,b,'alpha',4*a+b,'LC failures',lc,'strict dips',dips)

for c,a,b,mods in [(1,2,2,[]),(2,2,2,[{'p':2,'copies':1,'neighbors':[[0]]}]),
                    (2,3,3,[{'p':3,'copies':1,'neighbors':[[0,1],[1,2]]}])]:
    spec={'c':c,'a':a,'b':b,'modules':mods}
    m=c*a+b
    ed=list(graph_edges(spec))
    ne=[0]*(2*m)
    for v,w in ed:ne[v]|=1<<w;ne[w]|=1<<v
    counts=[0]*(m+1); maximal=0
    for s in range(1<<(2*m)):
        forbidden=0;t=s
        while t:
            v=t&-t;t^=v;forbidden|=ne[v.bit_length()-1]
            if forbidden&s:break
        if forbidden&s:continue
        counts[s.bit_count()]+=1
        if s|forbidden==(1<<(2*m))-1:
            maximal+=1;assert s.bit_count()==m
    assert counts==polynomial(spec)
    print('literal subset comparison',2*m,'vertices',len(ed),'edges, subsets',1<<(2*m),'maximal independent sets',maximal)
    if c==2:
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)/f'control_{2*m}v'
            folder.mkdir()
            (folder/'vertices.txt').write_text(' '.join(map(str,range(2*m))))
            (folder/'edges.tsv').write_text('\n'.join(f'{v} {w}' for v,w in ed))
            lc,dips=failures(counts)
            (folder/'certificate.json').write_text(json.dumps({'coefficients':counts,'lc_failures':lc,'strict_dips':dips}))
            assert audit(folder)==counts
