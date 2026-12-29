"""Cross-check Census.py one placement at a time on selected boundaries."""
from Census import *
from collections import Counter
import joins
for R in [641,642,643,644,812,1030,1488]:
    counts=Counter()
    for x in range(-R,R):
        for p in ((x,R),(R,-x),(-x,-R),(-R,x)):
            t=test(p)
            if 'Unresolved' in t:counts['left']+=1
            elif 'strip certificates' in t:counts['ring']+=1
            elif 'rejoining' in t:counts['joins']+=1
            elif 'Proved highway' in t:counts['main']+=1
            else:raise ValueError(t)
        joins.visits.cache_clear()
    assert sum(counts.values())==8*R
    assert counts['main']==bulk(R)-bulk(R-1)
    assert counts['ring']==diagonal(R)-diagonal(R-1)
    assert counts['joins']==same(R)-same(R-1)
    print(R,*(counts[k] for k in ('main','ring','joins','left')))
