"""Export explicit labeled graphs, complete exact coefficients, and local certificates."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from construction import graph_edges, polynomial
from phase_polynomials import failures

ROOT=Path(__file__).resolve().parents[1]
SPECS={
    'lc':{'c':4,'a':117,'b':215,'modules':[{'p':13,'copies':9,'neighbors':
             [sorted((j+d)%13 for d in (0,1,8,10)) for j in range(9)]}]},
    'unimodal':{'c':4,'a':123,'b':203,'modules':[
            {'p':13,'copies':3,'neighbors':[sorted((j+d)%13 for d in (0,2,5,6,8)) for j in range(6)]},
            {'p':4,'copies':16,'neighbors':[[0,1,2,3]]}]}
}

def write_json(path,x):path.write_text(json.dumps(x,indent=2)+'\n', encoding='utf-8', newline='\n')
def build(name,spec,data_root=ROOT/'data',verbose=True):
    folder=data_root/('witness_'+name)
    folder.mkdir(exist_ok=True)
    m=spec['a']*spec['c']+spec['b']
    edges=sorted(graph_edges(spec))
    (folder/'vertices.txt').write_text(''.join(f'{i}\n' for i in range(2*m)), encoding='utf-8', newline='\n')
    (folder/'edges.tsv').write_text(''.join(f'{i}\t{j}\n' for i,j in edges), encoding='utf-8', newline='\n')
    write_json(folder/'specification.json',spec)
    s=polynomial(spec)
    lc,uni=failures(s)
    k=lc[0] if name=='lc' else uni[0]
    local={'index':k,'s_previous':s[k-1],'s_at':s[k],'s_next':s[k+1],
           'lc_defect':s[k-1]*s[k+1]-s[k]**2,
           'left_minus_center':s[k-1]-s[k],'right_minus_center':s[k+1]-s[k]}
    peak=s.index(max(s))
    is_unimodal=all(s[j]<=s[j+1] for j in range(peak)) and all(s[j]>=s[j+1] for j in range(peak,m))
    cert={'unimodal_allowing_plateaus':is_unimodal,'global_maxima':[j for j in range(m+1) if s[j]==s[peak]],'order':2*m,'edges':len(edges),'alpha':m,'lc_failures':lc,'strict_dips':uni,'local':local,
          'coefficients':s}
    write_json(folder/'certificate.json',cert)
    if not verbose:
        return
    print(name,'order',2*m,'edges',len(edges),'alpha',m,'lc',lc,'dips',uni)
    print('index',k,'s[k-1], s[k], s[k+1]:',s[k-1],s[k],s[k+1],sep='\n')
    print('exact LC defect',local['lc_defect'])
    print('left minus centre, right minus centre',local['left_minus_center'],local['right_minus_center'])
if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='regenerate in a temporary directory and compare')
    args = parser.parse_args()
    if args.check:
        with TemporaryDirectory() as temporary:
            temporary = Path(temporary)
            for name, spec in SPECS.items():
                build(name, spec, temporary, verbose=False)
                for generated in sorted((temporary / ('witness_' + name)).iterdir()):
                    archived = ROOT / 'data' / generated.relative_to(temporary)
                    if generated.read_bytes() != archived.read_bytes():
                        raise ValueError(f'Construction differs at {archived.relative_to(ROOT).as_posix()}')
                print(f'{name}: regenerated specification, vertices, edges and certificate match.')
    else:
        for name, spec in SPECS.items():
            build(name, spec)
