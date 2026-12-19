#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
using namespace std;
struct Clause { int start,len,n; };
int main(int argc,char **argv) {
  vector<int> refs;
  refs.reserve(13000000);
  vector<Clause> clauses(222510,{0,0,-1});
  ifstream src(argv[1]);
  string line;
  int final=-1,cnt=0;
  while(getline(src,line)){
    const char *p=line.c_str(); char *q;
    long id=strtol(p,&q,10);
    assert(id>0);p=q;
    while(*p==' ')++p;
    if(*p=='d') continue;
    int n=0;
    while(true){
      int l=strtol(p,&q,10);
      assert(q!=p);p=q;if(!l)break;++n;
    }
    int start=refs.size();
    while(true){
      int l=strtol(p,&q,10);
      assert(q!=p && l>=0 && l<id);p=q;if(!l)break;
      refs.push_back(l);
    }
    if(id>=clauses.size())clauses.resize(id+1,{0,0,-1});
    clauses[id]={start,int(refs.size())-start,n};
    cnt++;
    if(!n){final=id;break;}
  }
  assert(final>0);
  vector<char> seen(final+1);
  seen[final]=1;
  long steps=0,arcs=0,terms=0,bases=0;
  for(int i=final;i>0;--i){
    if(!seen[i])continue;
    Clause c=clauses[i];
    if(c.n<0){assert(i<=222509);++bases;continue;}
    ++steps;arcs+=c.len;terms+=c.n;
    for(int j=0;j<c.len;++j)seen[refs[c.start+j]]=1;
  }
  printf("%ld %ld %ld %ld %d\n",arcs,steps,terms,bases,cnt);
}
