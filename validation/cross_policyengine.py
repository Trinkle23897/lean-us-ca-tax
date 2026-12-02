"""Compare 2025 US and California ordinary tax on the same taxable income."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from decimal import Decimal
from importlib.metadata import version
from pathlib import Path

import numpy as np
import policyengine_us
import pymupdf
from bs4 import BeautifulSoup

PE_SHA = "50af7fba6908a17bff784c297440acd179252136"
PE_FILES = "6354f317c9c262829644be835ee146a5bc9537523dccaf26489e07b66b118bbe"
STATUSES = ("SINGLE", "JOINT", "SEPARATE", "HEAD_OF_HOUSEHOLD", "SURVIVING_SPOUSE")
# IRS Rev. Proc. 2024-40, section 2.01 tables 1-4
US_EDGES = (
    (11925, 48475, 103350, 197300, 250525, 626350),
    (23850, 96950, 206700, 394600, 501050, 751600),
    (11925, 48475, 103350, 197300, 250525, 375800),
    (17000, 64850, 103350, 197300, 250500, 626350),
)
US_RATES = (100, 120, 220, 240, 320, 350, 370)  # thousandths
US_COLUMN = (0, 1, 2, 3, 1)
CA_COLUMN = (0, 1, 0, 2, 1)

IRS_SHA = "482e9c487c608f1bbeaceef35bc3c0933e8b35443cfff447e4279d590468364a"
FTB_SHA = "0414ffb02dbcd209966f5fe9bbdfeffd55816cc8d86a08501fd9ef7d79e7087d"


def rows(file, fed):
    expected = IRS_SHA if fed else FTB_SHA
    if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Unexpected 2025 tax table PDF edition: {file}")
    start, stop, count, width = (0, 100000, 2062, 6) if fed else (1, 100001, 1001, 5)
    table = []
    with pymupdf.open(file) as pdf:
        for page in range(67, 79) if fed else range(len(pdf)):
            nums = []
            for word in pdf[page].get_text().splitlines():
                s = word.strip().replace("$", "").replace(",", "")
                if s.isdecimal():
                    nums.append(int(s))
            j = 0
            while j + width <= len(nums):
                lo, hi, *tax = nums[j:j + width]
                end = hi if fed else hi + 1
                if lo != start or not (start < end <= min(start + 100, stop)):
                    j += 1
                    continue
                table.append((lo, end, tax))
                start = end
                j += width
    if len(table) != count or start != stop:
        raise ValueError(f"Incomplete tax table at {start} after {len(table)} rows")
    return table


def model_hash(root):
    files = [next(root.rglob(name + ".py")) for name in (
        "income_tax_main_rates", "tax_at_main_rates", "ca_income_tax_before_credits",
        "ca_mental_health_services_tax",
    )]
    gov = root / "parameters" / "gov"
    files.extend((gov / "irs/income").glob("bracket*.yaml"))
    files.extend((gov / "states/ca/tax/income/rates").rglob("*.yaml"))
    files.append(gov / "states/ca/tax/income/mental_health_services.yaml")
    digest = hashlib.sha256()
    for f in sorted(files):
        digest.update(f.relative_to(root).as_posix().encode())
        digest.update(hashlib.sha256(f.read_bytes()).digest())
    return digest.hexdigest()


def ca_bands(file):
    """Read the three schedules and printed base amounts in the FTB 540 booklet."""
    bands = []
    for table in BeautifulSoup(file.read_bytes(), "html.parser").select("table"):
        if "9.30%" not in table.get_text():
            continue
        group = []
        for row in table.select("tr")[3:]:
            lo, hi, text = [re.sub(r"\s*,\s*|\$", "", c.get_text(strip=True)) for c in row.select("td")]
            base, rate, lower = re.fullmatch(
                r"(\d+\.\d+) \+ (\d+\.\d+)% of the amount over (\d+)", text
            ).groups()
            if lo != lower or (group and group[-1][1] != int(lo)):
                raise ValueError(f"Unexpected schedule at {lo}")
            group.append((int(lo), int(hi) if hi.isdigit() else None,
                          int(Decimal(base) * 100), int(Decimal(rate) * 10)))
        bands.append(group)
    if len(bands) != 3 or any(len(g) != 9 for g in bands):
        raise ValueError("Expected the 2025 X, Y and Z schedules")
    return bands


def grid(bands):
    edges = {100000, 1000000}
    edges.update(v for group in US_EDGES for v in group)
    edges.update(lo for group in bands for lo, _, _, _ in group)
    points = set(range(100001))
    points.update(range(100001, 2000001, 997))
    points.update(t + d for t in edges for d in (-1, 0, 1) if t + d >= 0)
    points.update((125000, 1000049, 1000050, 1000051, 2000000))
    return np.array(sorted(points), dtype=np.int64)


LEAN = """
import TaxLaw.CheckFederalOrdinary
import TaxLaw.CheckStateSchedule

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let lines ← IO.FS.lines (args.head!)
  let statuses : Array TaxCode.Individual.Filing := #[.single, .mfj, .mfs, .hoh, .qss]
  for f in statuses do
    for line in lines do
      let x := line.toNat!
      let us := TaxLaw.CheckFederalOrdinary.ordinary (.individual f false) x
      let ca := TaxLaw.CheckStateSchedule.due (.person f false false) x
      let bh := California.behavioralHealth x
      out.putStrLn s!"{x},{us},{ca},{bh}"
"""


def lean_outputs(project, incomes):
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        code, args, results = d / "Compare.lean", d / "incomes", d / "amounts"
        code.write_text(LEAN)
        args.write_text("\n".join(map(str, incomes)))
        with results.open("wb") as stream:
            subprocess.run(["lake", "env", "lean", "--run", code, args], cwd=project, stdout=stream, check=True)
        vals = np.loadtxt(results, dtype=np.int64, delimiter=",").reshape(len(STATUSES), len(incomes), 4)
        if not np.all(vals[:, :, 0] == incomes):
            raise ValueError("Incorrect order in Lean data")
        return vals[:, :, 1:]


def simulate(incomes, status):
    size = len(incomes)
    fields = {
        "ca_taxable_income": incomes.tolist(),
        "taxable_income_plus_section_911_exclusion": incomes.tolist(),
        "capital_gains_excluded_from_taxable_income": [0] * size,
        "foreign_earned_income_exclusion": [0] * size,
        "filing_status": [status] * size,
        "state_code": ["CA"] * size,
    }
    sim = policyengine_us.Simulation(situation={k: {"2025": v} for k, v in fields.items()})
    outputs = ("income_tax_main_rates", "ca_income_tax_before_credits", "ca_mental_health_services_tax")
    return np.transpose([sim.calculate(name, 2025) for name in outputs]).astype(np.float64)


def marginal(incomes, starts, rates):
    # Sum the widths times their marginal rates in thousandths of a dollar.
    value = np.zeros_like(incomes)
    for lo, hi, rate in zip(starts, [*starts[1:], incomes[-1]], rates):
        value += np.clip(incomes - lo, 0, hi - lo) * rate
    return value


def references(incomes, i, fed, ca, bands):
    us_col, ca_col = US_COLUMN[i], CA_COLUMN[i]
    group = bands[ca_col]
    us = marginal(incomes, [0, *US_EDGES[us_col]], US_RATES)
    state = marginal(incomes, [b[0] for b in group], [b[3] for b in group])
    bh = np.maximum(incomes - 1000000, 0) * 10
    continuous = np.stack((us, state, bh), axis=1)
    due = (continuous + 500) // 1000
    # California's printed base is already in cents. The project rounds
    # marginal tax to a cent and the resulting line to a whole dollar.
    for lo, _, cents, rate in group:
        above = incomes > lo
        marginal_cents = ((incomes[above] - lo) * rate + 5) // 10
        due[above, 1] = (cents + marginal_cents + 50) // 100
    # At these indices the grid is contiguous and index == income.
    for lo, end, values in fed:
        due[lo:end, 0] = values[us_col]
    for lo, end, values in ca:
        due[lo:end, 1] = values[ca_col]
    return continuous, due


def compare(incomes, name, official, outputs, pe, exact, table, diffs, status):
    wrong = np.flatnonzero(outputs != official)
    if len(wrong):
        j = wrong[0]
        raise AssertionError((status, name, int(incomes[j]), int(outputs[j]), int(official[j])))
    # Check the raw simulation against exact integration before attributing
    # differences to a table or to rounding. Simulation stores float32.
    if not np.isfinite(pe).all():
        raise ValueError(f"{name} returned a nonfinite amount for {status}")
    error = np.abs(pe - exact / 1000.0)
    tolerance = np.spacing(pe.astype(np.float32)) + 1e-7
    if np.any(error > tolerance):
        j = np.argmax(error - tolerance)
        raise AssertionError(("marginal", status, name, int(incomes[j]), pe[j], int(exact[j])))
    rounded = np.floor(pe + 0.5).astype(np.int64)
    continuous = (exact + 500) // 1000
    mask = rounded != outputs
    by_table = mask & table
    by_schedule = mask & ~table & (rounded == continuous)
    by_float = mask & ~table & (rounded != continuous)
    if np.any((by_table & (rounded != continuous)) | (by_float & (outputs != continuous))):
        raise ValueError(f"Multiple causes need review for {name} and {status}")
    diff = np.abs(rounded - outputs)
    worst = np.argmax(diff)
    if diffs:
        for j in np.flatnonzero(mask):
            cause = "table" if table[j] else ("schedule" if rounded[j] == continuous[j] else "float32")
            diffs.write(f"{status},{name},{incomes[j]},{pe[j]:.9f},{exact[j]},{outputs[j]},{cause}\n")
    return {"inputs": len(incomes), "equal": int(np.sum(~mask)), "table": int(by_table.sum()),
            "schedule": int(by_schedule.sum()), "float32": int(by_float.sum()),
            "largest_gap": int(diff[worst]), "example": [int(incomes[worst]), float(pe[worst]), int(outputs[worst])]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--irs", type=Path, required=True, help="2025 Instructions for Form 1040 PDF")
    parser.add_argument("--ftb", type=Path, required=True, help="2025 FTB Tax Table PDF")
    parser.add_argument("--booklet", type=Path, required=True, help="2025 FTB 540 booklet HTML")
    parser.add_argument("--diff-csv", type=argparse.FileType("x"))
    args = parser.parse_args()
    if (version("policyengine-us"), version("policyengine-core")) != ("2.162.1", "3.37.2"):
        raise ValueError("Expected PolicyEngine US 2.162.1 and core 3.37.2")
    if model_hash(Path(policyengine_us.__file__).parent) != PE_FILES:
        raise ValueError(f"Model and rate files must match {PE_SHA}")
    fed, ca, bands = rows(args.irs, True), rows(args.ftb, False), ca_bands(args.booklet)
    incomes = grid(bands)
    lean = lean_outputs(args.project, incomes)
    names = ("US", "CA", "CA_surtax")
    tables = (incomes < 100000, incomes <= 100000, np.zeros(len(incomes), dtype=bool))
    if args.diff_csv:
        args.diff_csv.write("status,rule,taxable_dollars,simulation_dollars,continuous_mills,lean_dollars,method\n")
    results = {}
    for i, status in enumerate(STATUSES):
        pe = simulate(incomes, status)
        exact, due = references(incomes, i, fed, ca, bands)
        results[status] = {
            name: compare(incomes, name, due[:, k], lean[i, :, k], pe[:, k], exact[:, k],
                          tables[k], args.diff_csv, status)
            for k, name in enumerate(names)
        }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
