"""Refresh triangle-conjecture queries, saving optional API snapshots in the current directory."""
from pathlib import Path
import urllib.parse, subprocess, json, xml.etree.ElementTree as ET,time,hashlib
def get(url, path):
    print(url,flush=True)
    code=subprocess.call(['curl','--max-time','30','--retry','1','-fsSL',url,'-o',path])
    if not code: print('sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest())
    return code==0
for i,term in enumerate(['titles.title:"Caccetta"','titles.title:"Haggkvist"','titles.title:"directed triangle"','titles.title:"Häggkvist"']):
    u='https://api.datacite.org/dois?'+urllib.parse.urlencode({'query':term,'page[size]':100,'sort':'-created'})
    if not get(u,f'ch{i}.json'):continue
    d=json.load(open(f'ch{i}.json'));print('results', d['meta']['total'])
    for n,row in enumerate(d['data']):
        a=row['attributes']
        if n<6 or a['updated'][:10]>='2026-12-17': print(a['updated'],row['id'],a['titles'][0]['title'])
for i,term in enumerate(['all:"Caccetta"','all:"directed triangle"','all:"Haggkvist" AND all:"outdegree"']):
    if i: time.sleep(4)
    u='https://export.arxiv.org/api/query?'+urllib.parse.urlencode({'search_query':term,'sortBy':'lastUpdatedDate','sortOrder':'descending','max_results':18})
    if not get(u,f'ar{i}.xml'):continue
    for row in ET.parse(f'ar{i}.xml').findall('{*}entry')[:8]:print(' '.join(row.findtext('{*}'+key) for key in ['updated','id','title']).replace('\n',' '))
