"""Compare Dec 19 refresh against the Dec 17 local baseline where available."""
from pathlib import Path
import json
import xml.etree.ElementTree as ET
import hashlib

def records(path):
    if path.suffix == '.json':
        response = json.loads(path.read_bytes())
        assert response['meta']['total'] == len(response['data'])
        return {(row['id'], row['attributes']['updated']) for row in response['data']}
    return {(e.findtext('{*}id'),e.findtext('{*}updated')) for e in ET.parse(path).findall('{*}entry')}

base = Path('../../../twentieth')
prior = {'ar0.xml':'ch.xml', 'ch0.json':'ch0.json','ch1.json':'ch1.json'}
for name in [f'ch{i}.json' for i in range(4)] + [f'ar{i}.xml' for i in range(3)]:
    hits = records(Path(name))
    print(name,len(hits),'hits. Latest update',max(d for _,d in hits))
    print('  since 17 Dec',sorted((k,d) for k,d in hits if d >= '2026-12-17'))
    if name in prior and (base/prior[name]).exists():
        print('  symmetric difference from previous snapshot',sorted(hits ^ records(base/prior[name])))
for paper in ['2611.22909','2612.20914']:
    pdf = Path('../../../sources')/(paper+'.pdf')
    if pdf.exists(): print(pdf,hashlib.sha256(pdf.read_bytes()).hexdigest())
