"""Run both 2025 tax projects on synthetic federal returns and table boundaries."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess

UPSTREAM = '8f258a317d13d49d87bf7bce0a396355e24b9250'
CANONICAL = '579bf49ec12c11e97f2a433ee7de6082f5422f8163bd9d8725132dd2816158f0'
HERE = Path(__file__).resolve().parent
COLUMNS = ['single', 'mfj', 'mfs', 'hoh', 'qss']
FIELDS = ['6b', '11b', '12e', 's1a_deductions', 'qbi_deduction', '14', '15',
          '16', '19', '21', '22', '23', '24', '27a', '28', '32']


def households():
    cases = []
    def add(group, **data):
        x = dict(id=f'{group}.{len(cases)}', status=0, age=35, spouseAge=35, blind=False,
                 children=0, childAge=3, wages=50000, interest=0, dividends=0,
                 benefits=0, profit=0, loan=0, tips=0, ot=0, car=0, salt=0,
                 hsaPaid=0, hsaDraw=0, medical=0, shortGain=0, longGain=0)
        x.update(data)
        x['status'] = COLUMNS[x['status']]
        cases.append(x)

    for j, deduction in enumerate([15750,31500,15750,23625,31500]):
        family = dict(status=j, children=int(j >= 3))
        for w in [1,2499,2500,2501,10000,19999,25000,50000,74999,75000,
                  99999,100000,124999,125000,125001,199999,200000,200001,249999,
                  250000,250001,400001,725000,1100000]:
            add('pay', wages=w, **family)
        for taxable in [0,4,5,9,10,14,15,2999,3000,99999,100000,100001]:
            add('bracket', wages=deduction+taxable, **family)
        base = 150000 if j==1 else 75000
        for delta in [-1,0,1,9,99,49999,99999,100000]:
            add('senior', wages=base+delta, age=65, spouseAge=65, **family)
        add('blind', age=65, blind=True, **family)
        for w in [80000,85000,85003,92500,99999,100000,170001,185000,200000]:
            add('student', wages=w, loan=2800, **family)
        for d in [1,17,1000,40000]:
            add('dividend', wages=64000, dividends=d, **family)
        threshold = [200000,250000,125000,200000,250000][j]
        for w in [threshold-500,threshold+1,threshold+166,threshold+500,400357]:
            add('surtax', wages=w, dividends=1000, interest=333, **family)
    for j in [0,1,2,4]:
        family = dict(status=j, children=int(j==4))
        for delta in [-1,0,1,999,1000,1001]:
            add('tips-ot', wages=(300000 if j==1 else 150000)+delta,
                tips=26000, ot=12800, **family)
            add('car', wages=(200000 if j==1 else 100000)+delta, car=10200, **family)
            add('salt', wages=(250000 if j==2 else 500000)+delta, salt=51000, **family)
    for age,n in [(3,1),(3,2),(3,3),(16,1),(17,1)]:
        for w in [2499,2500,2501,9500,23001,40000,52000,68675,200000,200001]:
            add('child', wages=w, status=3, children=n, childAge=age)
    for j in [0,1]:
        for w in [3000,15000,15001,22000,24000,24001,30001,40000,75019]:
            add('benefit', wages=w, status=j, age=67, benefits=20000)
    for w in [500,50000,176000]:
        for p in [432,433,434,1000,2000,10001,25000]:
            add('business', wages=w, profit=p)
    for w in [9000,50000]:
        for paid,used in [(0,0),(0,800),(3000,767),(4300,800)]:
            add('hsa', wages=w, age=23, hsaPaid=paid, hsaDraw=800, medical=used)
    # Deductions and credits close to a table step or eligibility threshold.
    for wages, tax in [(85003,15754),(85005,15756),(85008,15759)]:
        add('student-edge', wages=wages, loan=2500, salt=tax)
    add('senior-edge', wages=150009, status=1, age=65, spouseAge=65, salt=38011)
    for j in [0,1,2,3,4]:
        family = dict(status=j, children=int(j>=3))
        for loss in [1499,1500,1501,2999,3000,3001]:
            add('loss', wages=100000, shortGain=2000, longGain=-(loss+2000), **family)
        for w in [64099,64100,64101,115749,115750,250000]:
            add('gain', wages=w, shortGain=-100, longGain=2510, dividends=500, **family)
    for children in [0,1,3]:
        for interest in [11949,11950,11951]:
            add('eic-edge', wages=1000, interest=interest, status=3 if children else 0,
                children=children)
    return cases


def table_inputs(external):
    points, expected = [], []
    for i, name in enumerate(['tax_table','eic_0','eic_1','eic_2','eic_3']):
        path = external / 'canonical/2025/tables' / (name + '.json')
        table = json.loads(path.read_text())['table']
        for band in table['bands']:
            for n, column in enumerate(table['columns']):
                for label in column['statuses'] if not i else column['statuses'][:1]:
                    assert band['at_least']%100 == band['less_than']%100 == 0
                    start, stop = band['at_least']//100, band['less_than']//100
                    for income in sorted({start, stop-1}):
                        points.append([i,[label,income]])
                        expected.append(band['tax'][n])
    return points, expected


def run_ours(repo, lean, mode, path):
    env = os.environ.copy()
    env['LEAN_PATH'] = str(repo / '.lake/build/lib/lean')
    env['LEAN_NUM_THREADS'] = '2'
    args = [lean,'--trust=0','--run', HERE / 'CompareEmmilco.lean', mode, path]
    return subprocess.check_output(args, text=True, cwd=repo, env=env).splitlines()


def dollars(cents):
    return (1 if cents >= 0 else -1) * ((abs(cents) + 50)//100)


def external_returns(root, work, facts):
    command = ['node', HERE / 'compare_emmilco.mjs', work / 'cases.json']
    rows = list(map(json.loads, subprocess.check_output(command, cwd=root, text=True).splitlines()))
    with (work / 'upstream-inputs.jsonl').open('w') as stream:
        for case, row in zip(facts, rows, strict=True):
            assert case['id'] == row['id']
            stream.write(json.dumps(dict(id=case['id'], inputs=row.pop('inputs'))) + '\n')
    command = [root / 'lean/.lake/build/bin/taxeval', '--canonical', 'canonical/2025']
    with (work / 'upstream-inputs.jsonl').open() as stream:
        proc = subprocess.Popen(command, cwd=root, stdin=stream, stdout=subprocess.PIPE, text=True)
        try:
            for answer, ts in zip(map(json.loads, proc.stdout), rows, strict=True):
                if answer['id'] != ts['id'] or 'values' not in answer:
                    raise ValueError(f"Upstream evaluator failed on {ts['id']}")
                for field in ['1z'] + FIELDS:
                    full = 'f1040.' + ('line' + field if field[0].isdigit() else field)
                    value = answer['values'][full]
                    observed = value.get('cents') if value['kind'] == 'money' else value
                    if observed != ts[field]:
                        raise ValueError(f"Upstream evaluators disagree at {ts['id']}, {field}")
        finally:
            proc.stdout.close()
            if proc.wait() != 0:
                raise RuntimeError('Upstream Lean execution failed')
    return rows


def compare(repo, ext, work, lean):
    sha = subprocess.check_output(['git','rev-parse','HEAD'], cwd=ext, text=True).strip()
    if sha != UPSTREAM:
        raise ValueError(f'Expected {UPSTREAM}, got {sha}')
    subprocess.run(['git','diff','--quiet','HEAD'], cwd=ext, check=True)
    # Both upstream interpreters read this generated directory outside Git.
    digest = hashlib.sha256()
    for file in sorted((ext / 'canonical/2025').glob('*.json')):
        digest.update(file.name.encode() + b'\0' + file.read_bytes() + b'\0')
    if digest.hexdigest() != CANONICAL:
        raise ValueError('Rebuild the 2025 forms from a clean pinned checkout')
    work.mkdir(parents=True, exist_ok=True)
    points, expected = table_inputs(ext)
    (work / 'points.json').write_text(json.dumps(points))
    cells = run_ours(repo, lean, 'tables', work / 'points.json')
    mismatch = [(k,a,b) for k,a,b in zip(points, map(int,cells), expected, strict=True)
                if a*100 != b]
    print(f'Boundary checks {len(points)}, differences {len(mismatch)}', flush=True)
    facts = households()
    (work / 'cases.json').write_text(json.dumps(facts))
    ours = list(map(json.loads, run_ours(repo, lean, 'returns', work / 'cases.json')))
    theirs = external_returns(ext, work, facts)
    summary = Counter(table_points=len(points), table_differences=len(mismatch),
                      cases=len(facts), line_pairs=len(facts)*len(FIELDS), unavailable=0)
    details = []
    for c,a,b in zip(facts,ours,theirs,strict=True):
        assert c['id'] == a['id'] == b['id']
        assert b['1z'] == 100*c['wages'], c['id']
        classes = {}
        for k in FIELDS:
            x,y = a[k], b[k]
            if type(y) is not int:
                kind = 'unavailable'
            elif 100*x == y:
                kind = 'exact'
            elif x == dollars(y):
                kind = 'subdollar'
            else:
                kind = 'different'
            summary[kind] += 1
            classes[k] = kind
        complete = 'unavailable' not in classes.values()
        summary['complete_cases'] += complete
        summary['cases_differing'] += 'different' in classes.values()
        summary['tax24_differing'] += classes['24'] == 'different'
        summary['credits32_differing'] += classes['32'] == 'different'
        details.append(dict(facts=c, ours=a, upstreamCents=b, classification=classes))
    result = dict(commit=sha, summary=summary, tableDifferences=mismatch, returns=details)
    (work / 'comparison.json').write_text(json.dumps(result, ensure_ascii=False))
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('project', 'external', 'scratch'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--lean', default='lean', help='Lean executable of the project being audited')
    args = parser.parse_args()
    compare(args.project.resolve(), args.external.resolve(), args.scratch.resolve(), args.lean)
