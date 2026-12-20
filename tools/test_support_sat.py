"""Regression tests for the discovery tool. Run: python3 tools/test_support_sat.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import support_sat as s

def raises(f):
    try: f()
    except ValueError: return True
    return False

E18=[(0,0,0,1),(0,1,0,0),(1,0,1,0),(1,1,0,1),(1,1,0,2),(2,0,0,0),(2,1,0,1),(2,1,1,0)]
CORRECTED=sorted(set(s.PRINTED)-{(1,1,0,0)}|{(1,1,0,1)})
checks = [
    ("empty support is not realizable", s.realizable([],'a') is False),
    ("negative value rejected", raises(lambda: s.realizable([(-1,0,0,0)],'a'))),
    ("five entries rejected", raises(lambda: s.realizable([(0,0,0,0,0)],'a'))),
    ("value at cardinality rejected", raises(lambda: s.realizable([(3,0,0,0)],'a'))),
    ("zero cardinality rejected", raises(lambda: s.realizable([(0,0,0,0)],'a',(0,2,2,2)))),
    ("three cardinalities rejected", raises(lambda: s.realizable([(0,0,0,0)],'a',(3,2,2)))),
    ("unknown panel rejected", raises(lambda: s.realizable([(0,0,0,0)],'z'))),
    ("valid singleton realizable", s.realizable([(0,0,0,0)],'a') is True),
    ("printed list realizable by (a)", s.realizable(s.PRINTED,'a') is True),
    ("second list: (a) yes, (c) no", s.realizable(s.SECOND,'a') and not s.realizable(s.SECOND,'c')),
    ("eight events: (c) yes, (a) no", s.realizable(E18,'c',(3,2,2,3)) and not s.realizable(E18,'a',(3,2,2,3))),
    ("corrected: saturated yes, (a) no", s.realizable(CORRECTED,'sat') and not s.realizable(CORRECTED,'a')),
]
failed=[n for n,ok in checks if not ok]
for n,ok in checks: print(("ok  " if ok else "FAIL"), n)
sys.exit(1 if failed else 0)
