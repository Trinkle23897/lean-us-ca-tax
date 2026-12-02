#!/usr/bin/env python3
"""Reproduce the federal RuleSpec and PolicyEngine comparisons for TY2025."""

import argparse
from decimal import Decimal
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import subprocess
import tempfile

import yaml

from cross_rulespec import Engine, REVISION

SECTIONS = ("1211", "1222", "1411", "199A", "21")
GAINS = "us/policies/irs/rev-proc-2025-32/capital-gains.yaml"
SPEC_HASH = "5d99fafebaa66672812fe4e00dad776f7c30d6bcc67ffc4046e2fa3b4de7a05a"
PE_REVISION = "50af7fba6908a17bff784c297440acd179252136"
PE_HASH = "2ed2f23490b5583f4c63a6486c9edda38b34e1fe31d9b5f03bd9f6a542d745ce"
STATUS = ["single", "mfj", "mfs", "hoh", "qss", "corporation"]

# Filing status, current short and long gains and losses, ordinary corporate carry.
CAPITAL = [(i, 500, 500 + cap + d, 0, 0, 0)
           for i, cap in enumerate((3000, 3000, 1500, 3000, 3000, 0))
           for d in (-1, 0, 1)] + [
    (0, 0, 0, 0, 0, 0), (0, 1200, 300, 5000, 1000, 0),
    (0, 100, 1500, 3200, 300, 0), (2, 500, 100, 0, 7000, 0),
    (5, 100, 5000, 900, 2000, 3000), (5, 100, 500, 9000, 500, 3000)]
# Long gain, qualified dividends, gain elected on Form 4952.
QBI = [(50000, 0, 0), (50000, 0, 10000), (40000, 10000, 10000), (10000, 0, 5000)]
# AGI, box 14 H, signed MAGI adjustment specified for a negative H.
NIIT = [(195000, 0, None), (195000, 8000, None), (205000, -5000, 0),
        (205000, -5000, -3000), (205000, -5000, -5000)]
# Paid out of $30,000, spouse earnings, currently separated, spouse at home in July-Dec.
CARE = [(15001, 1000, True, False), (15000, 1000, True, False),
        (15001, 1000, True, True), (15001, 1000, False, True),
        (15001, 3000, False, True)]

LEAN = """import TaxLaw.CheckFederalCapital
import LawConflictExamples
import TaxLaw.CheckFederalTipAndPayroll

open TaxLaw TaxCode.Individual

def result {α} [Lean.ToJson α] (x : StatutoryCheck.Outcome α) : Lean.Json :=
  match x with
  | .ordinary y | .special y => Lean.toJson y
  | .needs s => Lean.Json.str s
  | .outside => Lean.Json.null

def capital (who : CheckFederalCapital.Recipient) (sg sl lg ll : Int) : Lean.Json :=
  result <| CheckFederalCapital.run
    ⟨who, [.shortEntry (100*sg), .shortEntry (-100*sl), .longEntry (100*lg), .longEntry (-100*ll)]⟩

def niit (agi h : Int) (delta : Option Int) : Lean.Json :=
  let p : CheckFederalInvestment.Person :=
    ⟨.resident .single, 100*agi, 0, 0, 0,
      ⟨⟨[⟨.receipt .interest 1000000 .investment, false⟩], 0⟩, [], 0⟩⟩
  result <| IndependentNIIT.individualK1 p (100*h) (delta.map (100*·))

def qbi (gain : Nat) : Lean.Json :=
  let pay : CheckFederalPay.Facts := {CheckFederalPay.dual with
    income := ⟨18500000, 0, 0, 0, 0⟩,
    payroll := ⟨[⟨[], some ⟨9000000,1000000⟩, false⟩], []⟩,
    spousePayroll := ⟨[],[]⟩ }
  result <| CheckFederalTipAndPayroll.trade ⟨pay, 8000000, 10000000, 100*gain⟩

def care (cost earn : Nat) (inHome : Bool) : Lean.Json :=
  let apart := SeparateCare.apart 365 30000 cost inHome
  let x := { CheckFederalPlacement2025.children with
    status := if apart then .single else .mfs, planPaid := 5000,
    employeeEarnings129 := 52000, spouseEarnings129 := earn,
    earningsLimit21 := 52000, agiAfterBenefit := 52000, availableTax := 1000 }
  let agi := 52000 + (CheckFederalPlacement2025.calculate x).taxable
  Lean.toJson (apart, result (CheckFederalPlacement2025.wages {x with agiAfterBenefit := agi}))
"""


def verify(root, files, expected):
    digest = sha256()
    for name in sorted(files):
        digest.update(name.encode() + b"\0" + (root / name).read_bytes() + b"\0")
    if digest.hexdigest() != expected:
        raise ValueError(f"Unexpected source files in {root}: {digest.hexdigest()}")


def require_failure(call, message):
    try:
        call()
    except RuntimeError as ex:
        if message in str(ex):
            return message
        raise
    raise ValueError(f"Expected the pinned engine to report: {message}")


def lean_values(args, tmp):
    """Run the actual section entries and the existing K-1 and separation helpers."""
    project = args.project.resolve()
    env = {**os.environ, "LEAN_NUM_THREADS": "1",
           "LEAN_PATH": os.pathsep.join([str(tmp), str(project / ".lake/build/lib/lean")])}

    def invoke(*opts, src=None):
        cmd = [args.lean, "--trust=0", *opts]
        result = subprocess.run(cmd, cwd=project, input=src, text=True, capture_output=True, env=env)
        if result.returncode:
            raise RuntimeError(result.stderr + result.stdout)
        return result.stdout

    invoke("-o", tmp / "LawConflictExamples.olean", "LawConflictExamples.lean")
    capital = []
    for i, sg, sl, lg, ll, old in CAPITAL:
        who = f".corporation {100 * old}" if i == 5 else f".individual .{STATUS[i]}"
        capital.append(f"capital ({who}) {sg} {sl} {lg} {ll}")
    niit = []
    for income, code_h, delta in NIIT:
        opt = "none" if delta is None else f"(some ({delta}))"
        niit.append(f"niit {income} ({code_h}) {opt}")
    tests = dict(capital=capital, niit=niit, missing=["niit 205000 (-5000) none"],
                 qbi=[f"qbi {gain + dividends}" for gain, dividends, _ in QBI],
                 care=[f"care {paid} {earn} {str(home).lower()}" for paid, earn, _, home in CARE],
                 thresholds=[f"CheckFederalInvestment.threshold (.resident .{s})" for s in STATUS[:5]])
    src = LEAN + "".join(f"#eval IO.println (Lean.toJson [{', '.join(group)}]).compress\n"
                         for group in tests.values())
    data = [json.loads(line) for line in invoke("--stdin", src=src).splitlines()]
    return dict(zip(tests, data, strict=True))


def program(n):
    return f"us/statutes/26/{n}.yaml"


def field(n, name):
    return f"us:statutes/26/{n}#{name}"


def compile_rules(args, tmp):
    # Limit discovery to the modules under study, including their complete import graph.
    root = tmp / "rulespec-us"
    deps = ("1/h", "1212/a/1", "172/c", "67/e", "911/d/6", "911/a/1")
    tests = [program(n + ".test") for n in SECTIONS]
    files = [program(n) for n in SECTIONS + deps] + tests + [GAINS]
    verify(args.rulespec, files, SPEC_HASH)
    for f in files:
        dst = root / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((args.rulespec / f).read_bytes())

    engine = Engine(root, args.engine, tmp / "artifacts")
    artifacts = {n: engine.compile(program(n)) for n in SECTIONS if n != "199A"}
    issue = require_failure(lambda: engine.compile(program("199A")), "unknown field `values`")
    # v0.2.2 rejects this single metadata block in an indirect dependency.
    # Keep the rules and source citation intact and verify the complete parsed document.
    gains = root / GAINS
    raw = gains.read_text()
    expected = yaml.safe_load(raw)
    del expected["module"]["source_verification"]["values"]
    updated = raw[:raw.index("    values:\n")] + raw[raw.index("rules:\n"):]
    if yaml.safe_load(updated) != expected:
        raise ValueError("Unexpected changes to capital-gains.yaml")
    gains.write_text(updated)
    artifacts["199A"] = engine.compile(program("199A"))
    fixtures = {n: yaml.safe_load((root / f).read_text())[5 if n == "21" else 0]["input"]
                for n, f in zip(SECTIONS, tests)}

    def query(n, outputs, inputs, year=2025, entity="TaxUnit"):
        # Each override names its original module, including imported facts.
        facts = fixtures[n].copy()
        for source, values in inputs.items():
            facts.update({field(source, f"input.{name}"): v for name, v in values.items()})
        keys = [field(n, name) for name in outputs]
        period = dict(period_kind="tax_year", start=f"{year}-01-01", end=f"{year}-12-31")
        out = engine.run(artifacts[n], entity, period, facts, keys)
        return [out[k] for k in keys]

    failures = dict(raw199A=issue)
    for n, output, missing in (
        ("199A", "qbi_taxable_income_limit", "qbi_taxable_income_limit"),
        ("1411", "net_investment_income_tax", "section_911_disallowed_deductions_and_exclusions"),
        ("21", "treated_as_not_married_under_section_21", "treated_as_not_married_under_section_21"),
    ):
        failures[n] = require_failure(lambda: query(n, [output], {}),
                                      f"`{missing}` has no formula version at 2025-01-01")
    return query, failures


def capital_cases(query, local):
    names = ["short_term_capital_gains", "short_term_capital_losses", "long_term_capital_gains",
             "long_term_capital_losses", "net_short_term_capital_gain", "net_short_term_capital_loss",
             "net_long_term_capital_gain", "net_long_term_capital_loss", "capital_gain_net_income",
             "net_capital_loss", "net_capital_gain"]
    gain = "gains_from_sales_or_exchanges_of_capital_assets"
    loss = "losses_from_sales_or_exchanges_of_capital_assets"
    rows = []
    for facts, got in zip(CAPITAL, local["capital"], strict=True):
        i, sg, sl, lg, ll, carry = facts
        corp = i == 5
        totals = {gain: sg + lg, loss: sl + ll + carry, "filing_status": 0 if corp else i}
        name = ("corporation" if corp else "other_taxpayer") + "_capital_losses_allowed"
        rs = query("1211", [name], {"1211": totals}, entity="Corporation" if corp else "TaxUnit")
        inputs = dict(taxpayer_is_corporation=corp)
        for time, g, l in [("not_more", sg, sl + carry), ("more", lg, ll)]:
            suffix = f"_held_{time}_than_one_year_taken_into_account_in_"
            inputs[gain + suffix + "gross_income"] = g
            inputs[loss + suffix + "taxable_income"] = l
        prior = dict(taxable_year_succeeds_loss_year=bool(carry),
                     taxable_years_between_loss_year_and_taxable_year=int(bool(carry)),
                     net_capital_loss_not_attributable_to_foreign_expropriation_loss=carry)
        rs += query("1222", names, {"1222": inputs, "1211": totals, "1212/a/1": prior})
        cents = [got["allowedLoss1211"]]
        cents += [got["gross"][k] for k in ("shortGains", "shortLosses", "longGains", "longLosses")]
        cents += [got[k] for k in ("netShortGain", "netShortLoss", "netLongGain", "netLongLoss",
                                   "capitalGainNetIncome", "netCapitalLoss", "netCapitalGain")]
        rows.append(dict(facts=facts, lean=[Decimal(n) / 100 for n in cents], rulespec=rs))
    return rows


def check_policyengine():
    import policyengine_us

    if (version("policyengine-us"), version("policyengine-core")) != ("2.162.1", "3.37.2"):
        raise ValueError("Expected policyengine-us 2.162.1 and policyengine-core 3.37.2")
    pkg = Path(policyengine_us.__file__).parent
    paths = [*(pkg / "variables").rglob("*.py"), *(pkg / "parameters").rglob("*.yaml")]
    verify(pkg, (p.relative_to(pkg).as_posix() for p in paths), PE_HASH)


def simulate(people, unit, outputs):
    import policyengine_us

    def dated(values):
        return {k: {"2025": v} for k, v in values.items()}

    persons = {f"p{i}": dated(p) for i, p in enumerate(people)}
    data = dict(people=persons, tax_units={"t": dict(members=list(persons), **dated(unit))},
                households={"h": dict(members=list(persons), state_code={"2025": "CO"})})
    sim = policyengine_us.Simulation(situation=data)
    return [sim.calculate(name, 2025)[0].item() for name in outputs]


def qbi_cases(query, local):
    rows = []
    for facts, got in zip(QBI, local["qbi"], strict=True):
        gain, dividends, elected = facts
        p = dict(age=65, long_term_capital_gains=gain, qualified_dividend_income=dividends,
                 investment_income_elected_form_4952=elected, qualified_business_income=80000)
        unit = dict(filing_status="JOINT", taxable_income_less_qbid=100000)
        rate_gain, cap_gain, deduction = simulate([p, dict(age=65)], unit,
            ["net_capital_gain", "section_199a_net_capital_gain", "qualified_business_income_deduction"])
        facts_h = dict(long_term_capital_gains=gain, qualified_dividend_income=dividends,
                       net_capital_gain_taken_into_account_as_investment_income_under_section_163_d_4_B_iii=elected)
        trade = dict(qualified_business_income=80000, taxable_income_computed_without_section_199A=100000,
                     aggregate_qualified_business_income_from_active_qualified_trades_or_businesses=80000,
                     filing_status=1)
        rs = query("199A", ["qualified_business_income_deduction"], {"1/h": facts_h, "199A": trade}, 2026)
        rows.append(dict(facts=facts, lean=Decimal(got["deductionCents"]) / 100, policyengine=deduction,
                         pe_rate_gain=rate_gain, pe_qbi_gain=cap_gain, rulespec_2026_compatible=rs[0]))
    return rows


def niit_cases(query, local):
    rows = []
    for facts, got in zip(NIIT, local["niit"], strict=True):
        agi, code_h, delta = facts
        p = dict(age=45, taxable_interest_income=10000, estate_income_net_investment_income_adjustment=code_h)
        if delta is not None:
            p["estate_income_niit_magi_adjustment"] = delta
        pe = simulate([p], dict(filing_status="SINGLE", adjusted_gross_income=agi),
                      ["net_investment_income", "niit_magi", "net_investment_income_tax"])
        # Restrict the comparison to amount arithmetic. Feed a precomputed investment
        # total since the statutory RuleSpec input schema has no K-1 field.
        inputs = dict(adjusted_gross_income=agi, rental_income=0, taxable_interest_income=10000 + code_h)
        nii = query("1411", ["net_investment_income"], {"1411": inputs})[0]
        outputs = ["net_investment_income", "niit_modified_adjusted_gross_income", "net_investment_income_tax"]
        raw = query("1411", outputs, {"1411": inputs}, 2026)
        inputs["adjusted_gross_income"] += code_h if delta is None else delta
        adjusted = query("1411", outputs, {"1411": inputs}, 2026)
        amounts = [Decimal(got["taxableNIICents"]) / 100, Decimal(got["adjustedIncomeCents"]) / 100,
                   Decimal(got["tax12000thsOfCent"]) / 1200000]
        rows.append(dict(facts=facts, lean=amounts, policyengine=pe, rulespec_2025_nii=nii,
                         rulespec_2026_raw_agi=raw, rulespec_2026_adjusted=adjusted))
    return rows


def care_cases(query, local):
    rows = []
    for facts, (apart, got) in zip(CARE, local["care"], strict=True):
        paid, spouse, separated, in_home = facts
        person = dict(age=35, is_separated=separated, employment_income=57000,
                      dependent_care_employer_benefits=5000)
        unit = dict(filing_status="SEPARATE", dependent_care_assistance_qualified_expenses=8000,
                    cdcc_qualified_care_expenses=8000, cdcc_credit_limit=1000, spouse_earned=spouse)
        people = [person, dict(age=7, is_cdcc_eligible=True), dict(age=8, is_cdcc_eligible=True)]
        pe = simulate(people, unit, ["cdcc_treated_as_unmarried", "dependent_care_assistance_exclusion",
                                     "taxable_dependent_care_benefits", "cdcc", "adjusted_gross_income",
                                     "min_head_spouse_earned"])
        inputs = dict(filing_status=2, married_at_close_of_taxable_year=True,
                      legally_separated_under_decree=False, furnishes_over_half_cost_of_household=paid > 15000,
                      maintains_household_principal_abode_of_qualifying_individual_more_than_half_year=True,
                      spouse_not_member_of_household_during_last_six_months=not in_home,
                      taxpayer_earned_income_for_cdcc=52000, spouse_earned_income_for_cdcc=spouse)
        rs = query("21", ["treated_as_not_married_under_section_21", "cdcc_earned_income_limit"],
                   {"21": inputs}, 2026)
        own = [apart, got["excluded"], got["taxable"], got["usedCredit"], 52000 + got["taxable"]]
        rows.append(dict(facts=facts, lean=own, policyengine=pe[:5], pe_earnings_limit=pe[5],
                         rulespec_2026_status_and_limit=rs))
    return rows


def run(args, tmp):
    query, failures = compile_rules(args, tmp)
    values = lean_values(args, tmp)
    check_policyengine()
    thresholds = []
    for i, cents in enumerate(values["thresholds"]):
        threshold = query("1411", ["niit_threshold_amount"], {"1411": dict(filing_status=i)})[0]
        thresholds.append(dict(status=STATUS[i], lean=Decimal(cents) / 100, rulespec=threshold))
    negative = [dict(age=45, taxable_interest_income=10000, estate_income_net_investment_income_adjustment=-5000)]
    unknown = simulate(negative, dict(filing_status="SINGLE", adjusted_gross_income=205000),
                       ["estate_income_niit_magi_adjustment", "net_investment_income_tax"])
    report = dict(rulespec_revision=REVISION, policyengine_revision=PE_REVISION, limitations=failures,
                  capital=capital_cases(query, values), thresholds=thresholds, qbi=qbi_cases(query, values),
                  niit=niit_cases(query, values), care=care_cases(query, values),
                  missing_h_allocation=dict(lean=values["missing"][0], policyengine_default=unknown))
    summary = {}
    for model, groups in [("rulespec", ("capital", "thresholds")), ("policyengine", ("qbi", "niit", "care"))]:
        rows = [row for group in groups for row in report[group]]
        matches = sum(row["lean"] == row[model] for row in rows)
        summary[model] = dict(matches=matches, differences=len(rows) - matches)
    return dict(summary_2025=summary, **report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path("."))
    parser.add_argument("--rulespec", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--lean", default="lean", help="Lean executable on PATH or absolute filename")
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
        output = run(args, Path(folder))
        print(json.dumps(output, default=float, sort_keys=True, separators=(",", ":"), allow_nan=False))
