"""Recheck a short set of public metadata queries from a writable directory."""
import json
import subprocess
import time
import urllib.parse as u
import xml.etree.ElementTree as ET
from pathlib import Path

def download(url,dest):
    print(url,flush=True)
    command=['curl','--fail','-sSL','--max-time','32',url,'-o',dest]
    return subprocess.run(command).returncode==0

def datacite(query,tag):
    url='https://api.datacite.org/dois?'+u.urlencode({'query':query,'page[size]':40,'sort':'-created'})
    if download(url,tag+'.json'):
        for entry in json.loads(Path(tag+'.json').read_text())['data']:
            t=entry['attributes']
            print(t['created'][:10],entry['id'],t['titles'][0]['title'])

def arxiv(query,tag):
    url='https://export.arxiv.org/api/query?'+u.urlencode({'search_query':query,'sortBy':'lastUpdatedDate','sortOrder':'descending','max_results':25})
    if download(url,tag+'.xml'):
        for z in ET.parse(tag+'.xml').findall('{*}entry'):
            print(z.findtext('{*}updated')[:10],z.findtext('{*}id'),' '.join(z.findtext('{*}title').split()))
    time.sleep(3.5)

if __name__=='__main__':
    subprocess.run(['git','ls-remote','https://github.com/openai/math.git','refs/heads/main'],check=True)
    datacite('titles.title:"union-closed"','frankl')
    datacite('titles.title:"Chen-Chvátal" OR titles.title:"metric lines"','metric')
    arxiv('all:"union-closed"','frankl')
    arxiv('all:"Chen-Chvátal" OR all:"Chen-Chvatal" OR all:"metric lines"','metric')
    arxiv('all:"Bermond-Thomassen" OR all:"Bermond and Thomassen"','bt')
