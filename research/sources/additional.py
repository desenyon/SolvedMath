from refresh import datacite,arxiv
if __name__=='__main__':
    datacite('"Bermond-Thomassen" OR "Bermond and Thomassen" OR "Bermond–Thomassen"','packing')
    datacite('"union-closed" AND ("minimum counterexample" OR "hypercube" OR "weighted" OR "isoperimetric")','edge')
    arxiv('all:"induced communities" OR all:"Frankl conjecture" OR all:"Frankl’s conjecture" OR all:"union closed sets conjecture"','claims')
