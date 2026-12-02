"""Compare TY2025 with selected functions of us-tax-code-lean at c666da3.
Sources are read from a separate checkout. No external Lean code is vendored.
"""

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


REVISION = "c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1"
DIGESTS = {
    "1": "7890193bebea4f358518eb74691d53542e52427cd4010dd80288ac7ac78da4e2",
    "11": "f30b9f7cf296ff293690d4bb9f92b69e822475a69b61e7591b1536f4ccfb171e",
    "24": "f5499e346a1a2ed5da371d66bd87f923bf7dea97661b5ce8a706f8e89126f118",
    "63": "afe50029bdb80553be04b04f8b859462f95977ba424668209fc314066632ac36",
    "164": "bffd9b71224da2610ebacac621422bf846670423355d6d5d4daa57aca58006b0",
    "1001": "90a5cde949fcd441ebe724abf69fec9f2820816aea61bd4b06c7aa2ecb9dc6cf",
    "1011": "d907777786ea0d646f65c49d5a0bf259696fa9022c5ed930f09d59f86d49d838",
    "1012": "fb13d80061a599e806c881bfefe029657e7a969fb0be3ec7017a219dfb8a7e5d",
    "1015": "6b5f50de31f3e1d32617d080d65d427562ff4d7beb82f2d73def0065600338c1",
    "1031": "2cedec96d4dcc975489f212f9d155cc5528cc1f58ceffe9f5c97d8f297e33e26",
    "1221": "a430f768ed8c1293f4978cdb0a0a6ca86006935687cac34818d934987668b383",
    "common": "34336a59a7ca110c2b28765e03971415d4f8fe269e0a61385ad764eeeb3b6455"
}
# Inclusive line ranges. Keep the actual computations byte for byte. Skip
# unused proofs, examples, imports, and instances supplied by Mathlib.
LINES = {
    1: [(56, 89), (92, 190)],
    11: [(39, 100)],
    24: [(45, 65), (67, 95), (98, 198)],
    164: [(53, 217)],
    1001: [(47, 156)],
    1011: [(38, 114)],
    1012: [(49, 73), (119, 181), (215, 223), (229, 251)],
    1015: [(45, 81), (84, 92), (99, 146)],
}
STD = {
    24: """
instance : Min Currency := inferInstanceAs (Min Int)
instance : DecidableLE Currency := inferInstanceAs (DecidableLE Int)
""",
    1015: """
instance : Add Currency := inferInstanceAs (Add Int)
instance : Mul Currency := inferInstanceAs (Mul Int)
instance : Min Currency := inferInstanceAs (Min Int)
instance : LT Currency := inferInstanceAs (LT Int)
instance : DecidableLT Currency := inferInstanceAs (DecidableLT Int)
instance : DecidableLE Date := fun a b => inferInstanceAs (Decidable (a.le b = true))
""",
}
# §24's nominal amounts are dollars in that file. The other comparisons
# use cents except §1221 (0/1). One security record represents one share.
EXTERNAL = {
    1: """
def run (who : FilingStatus) (base : Nat) : List Int :=
  [fromCurrency (calculate_tax who (dollars base))]
""",
    11: """
def run (base : Int) : List Int :=
  match section_11_tax ⟨"Example",false,false,false,false⟩ ⟨2025,by decide⟩ base with
  | none => []
  | some amount => [amount]
""",
    24: """
def run (available : Nat) : List Int :=
  let t : Taxpayer := ⟨.Single,42000,0,[⟨16,true,true⟩],42000,3213,0,natToCurrency available⟩
  let y : TaxYear := ⟨2025,by decide⟩
  let total : Int := final_credit t y
  let refunded : Int := refundable_credit t y
  [total * 100, refunded * 100]
""",
    63: """
#print axioms getBasicStandardDeduction
def run (status : FilingStatus) : List Int :=
  [getBasicStandardDeduction status ⟨2025,by decide⟩]
""",
    164: """
def run (paid : Nat) : List Int :=
  let t : TaxPaymentInfo := ⟨⟨(paid : Int),.State,.Income,false⟩,false,false,false,false,false⟩
  [calculateTotalDeduction [t] ⟨false⟩]
""",
    1001: """
def run (basis price inherited : Nat) (whole : Bool) : List Int :=
  let d : Disposition := ⟨(price : Int),0,0,0,(basis : Int),(inherited : Int),
    if inherited > 0 then some .LifeInterest else none,whole⟩
  let amounts := calculateGainLoss d
  [amounts.amountRealized,amounts.adjustedBasis,amounts.recognizedGain,amounts.recognizedLoss]
""",
    1011: """
def run (basis price value : Nat) (charity : Bool) : List Int :=
  [adjustedBasis ⟨(basis : Int),0,(price : Int),(value : Int),charity⟩]
""",
    1012: """
def run (yearA yearB : Nat) (singleElection : Bool) : List Int :=
  let a : Property := ⟨"A",.Stock false true,1000,⟨yearA,2,1⟩,0⟩
  let b : Property := ⟨"A",.Stock false true,3000,⟨yearB,6,1⟩,0⟩
  [determine_basis ⟨"1",[a,b],false,singleElection⟩ a .AverageBasis]
""",
    1015: """
def run (prior market tax : Nat) : List Int :=
  let b := calc_basis_gift ⟨⟨2025,1,15⟩,(prior : Int),(market : Int),(tax : Int)⟩
  [b.gainBasis,b.lossBasis]
""",
    1031: """
def run (basis market paid received : Nat) : List Int :=
  let oldValue : Int := (market : Int) + received - paid
  let transaction : PropertyExchange :=
    ⟨2025,.Single,⟨(basis : Int),oldValue⟩,⟨0,(market : Int)⟩,(paid : Int),(received : Int)⟩
  [calculateGainRealized transaction,calculateGainRecognized transaction,calculateNewBasis transaction]
""",
    1221: """
open TaxCode.Section1221
def run (asset : PropertyInfo) : List Int := [if isCapitalAsset asset then 1 else 0]
""",
}

LOCAL = """
import TaxLaw.CheckFederalIncomeTax
import TaxLaw.CheckCorporateFederal
import TaxLaw.CheckFederalChildCredit
import TaxLaw.CheckFederalTaxes
import TaxLaw.CheckFederalSale
import TaxLaw.IndependentBasis
import TaxLaw.AssetRules
import TaxLaw.FamilyBasis
import TaxLaw.Exchanges

open TaxLaw
def s1 (who : CheckFederalOrdinary.Owner) (base : Nat) : List Int :=
  let t : CheckFederalPersonalRates.Annual :=
    {source := .returnBasis (.reported63 ⟨who,base⟩), amounts := .formLines {}}
  match CheckFederalIncomeTax.run (.annual t) with
  | .ordinary (.annual a) => [100*a.regularFormDollars]
  | _ => []

def s11 (base : Int) : List Int :=
  match CheckCorporate.run11 {CheckCorporate.ordinaryYear with taxableIncomeCents := some base} with
  | .ordinary (.domestic tax) => [((tax : Int) / 100)]
  | _ => []

open CheckFederalChildCredit in
def s24 (available : Nat) : List Int :=
  let annual := {ordinaryIncome with
    taxBeforeCreditsCents := available*100,
    creditLimitWorksheetA2Cents := 0}
  match CheckFederalChildCredit.run (.personal ⟨filer,[summerChild],annual⟩) with
  | .ordinary (.used _ _ _ amounts) =>
    [((amounts.nonrefundableHundredthCent+amounts.refundableHundredthCent : Nat) : Int)/100,
      (amounts.refundableHundredthCent : Int)/100]
  | _ => []

def s63 (f : TaxCode.Individual.Filing) : List Int := [CheckFederalStandard.baseCents f]

def s164 (separate : Bool) (magi paid : Nat) : List Int :=
  let y : CheckFederalTaxes.Year :=
    { CheckFederalTaxes.separateYear with
      payor := .person (if separate then .mfs else .single),
      agiDollars := magi, anyForeignTaxCredit901 := false, total1401Cents := 0, additional1401b2Cents := 0,
      levies := [⟨.stateLocalDC,.income 2025,2025,paid,false,none,none,.own⟩] }
  match CheckFederalTaxes.run (.deduction y) with
  | .ordinary (.deductions a) => [(a.totalDeductibleTwentiethsOfCent : Int)/20]
  | _ => []

open CheckFederalSale in
def disposal (basis price inherited : Nat) (whole : Bool) : Transaction :=
  ⟨⟨.statutory ⟨basis,basis⟩,⟨0,0⟩,⟨0,0⟩,
       if inherited > 0 then .life else .other,whole,⟨inherited,inherited⟩⟩,
   ⟨price,0,0,0,0,0,0,0,0⟩,none,.full⟩

def s1001 (basis price inherited : Nat) (whole : Bool) : List Int :=
  match CheckFederalSale.run (.disposition (disposal basis price inherited whole)) with
  | .ordinary r =>
    match r.recognized with
    | some pnl => [r.realizedCents,r.gainBasisNumeratorCents,
        max 0 pnl.numeratorCents,max 0 (-pnl.numeratorCents)]
    | none => []
  | _ => []

def s1011 (basis price value : Nat) (charity : Bool) : List Int :=
  let q := disposal basis price 0 true
  let gift := if charity then some ⟨value,value-price,0,0⟩ else none
  match CheckFederalSale.run (.disposition {q with giftPart := gift}) with
  | .ordinary r => [(r.gainBasisNumeratorCents : Int)/r.denominator]
  | _ => []

open CheckFederalStockBasis in
def s1012 (yearA yearB : Nat) (singleElection : Bool) : List Int :=
  let lot (id y m paid : Nat) : CheckFederalSecurityAccounts.Lot :=
    { oldest with
      id := id, acquired := ⟨y,m,1⟩, units := 1, basisBeforeSale := ⟨paid,paid⟩,
      coveredUnder6045gAndRegulations := decide (y ≥ 2012),
      singleAccount := if singleElection then oldest.singleAccount else none,
      currentPlan := some {drip with dateAcquiredOrEnteredPlan := ⟨y,m,1⟩},
      election := if singleElection || y ≥ 2012 then .taxpayerWrittenSelection
        else .noncoveredReturnElection true }
  let q := { sample with
    inventory := [lot 1 yearA 2 1000,lot 2 yearB 6 3000],
    unitsRemoved := 1, event := .saleOrExchange 5000 }
  let amounts : StatutoryCheck.Outcome CheckFederalCostBasis.Result → List Int := fun out =>
    match out with
    | .ordinary (.portions r) => r.usedOrTransferred.map (fun b => b.gainBasis.centsNumerator)
    | _ => []
  match IndependentBasis.reviewedRun (.identify q) with
  | .ordinary r | .special r => amounts r.asAmended ++ amounts r.priorEntry
  | _ => []

def s1015 (prior market tax : Nat) : List Int :=
  let taxable := market - 1900000
  match Disposition.giftBasis false ⟨20250115,market,true,.gift (some prior) taxable tax⟩ with
  | .dual b => [b.gain,b.loss]
  | _ => []

def s1031 (basis market paid received : Nat) : List Int :=
  let result := Disposition.compute ⟨market,received,basis+paid⟩ true
  [result.realized,result.recognized,result.replacementBasis]

def stock : Assets.Asset :=
  ⟨true,false,false,.uncategorized,false,false,false,false,false,false,false,false,
   false,false,false,false,false⟩

def s1221 (a : Assets.Asset) : List Int :=
  match Assets.assetStatus false a with
  | some yes => [if yes then 1 else 0]
  | none => []
"""

def cases():
    checks = defaultdict(list)

    def add(number, details, left, right=None):
        checks[number].append((details, f"s{number} {left}", f"run {right or left}"))

    filers = {"single": "Single", "mfj": "MarriedFilingJointly", "mfs": "MarriedFilingSeparately",
              "qss": "QualifyingWidower", "hoh": "HeadOfHousehold", "trust": "Trust", "estate": "Estate"}
    for key, label in filers.items():
        party = "." + key if key in ("estate", "trust") else f"(.individual .{key} false)"
        for amount in (0, 11925, 48475, 50000, 99999, 100000, 103350, 250525, 626350):
            add(1, [key, amount], f"{party} {amount}", f".{label} {amount}")
    add(1, ["single", 65750], "(.individual .single false) 65750", ".Single 65750")
    for key, label in filers.items():
        if key not in ("trust", "estate"):
            add(63, key, "." + key, "." + label)
    for cents in (-100000, 0, 100, 5000000, 10000000):
        add(11, cents, f"({cents})")
    for room in (0, 1000, 2500):
        add(24, room, str(room))
    for who, magi, paid in [("single", 450000, 35000), ("single", 500000, 45000),
                            ("single", 550000, 50000), ("single", 600000, 42000),
                            ("mfs", 270000, 42000)]:
        add(164, [who, magi, paid], f"{str(who == 'mfs').lower()} {magi} {paid*100}", str(paid*100))
    for price in (300, 600, 1200):
        for inherited, whole in ((0, True), (250, True), (250, False)):
            add(1001, [600, price, inherited, whole],
                f"60000 {price*100} {inherited*100} {str(whole).lower()}")
    for yes in (False, True):
        add(1011, yes, f"600000 1000000 3000000 {str(yes).lower()}")
    for first, second in ((2011, 2011), (2011, 2013), (2013, 2014)):
        for election in (False, True):
            add(1012, [first, second, election], f"{first} {second} {str(election).lower()}")
    for basis, market, paid in [(69000, 119000, 40000), (20000, 50000, 6220),
                                (69000, 119000, 0), (119000, 69000, 0)]:
        add(1015, [basis, market, paid], f"{basis*100} {market*100} {paid*100}")
    for value, paid, received in ((650, 0, 0), (600, 0, 50), (750, 100, 0), (400, 0, 0)):
        add(1031, [500, value, paid, received], f"50000 {value*100} {paid*100} {received*100}")
    add(1221, "investment", "stock", "{tp := .Security}")
    add(1221, "inventory", "{stock with inventoryOrOrdinaryCustomerSale := true}", "{tp := .Inventory}")
    for music in ("false", "true"):
        add(1221, "composer-election-" + music,
            "{stock with work := .music, creatorOrBasisThroughCreator := true, electOnSaleOfMusic := " + music + "}",
            "{tp := .Creative, heldByCreator := true}")
    return checks


def verify(path, code):
    src = path.read_bytes()
    if hashlib.sha256(src).hexdigest() != DIGESTS[code]:
        raise RuntimeError(f"Unexpected source at {path}. Use {REVISION}.")
    return src.decode().splitlines(keepends=True)


def extracted(lines, number):
    parts = []
    for i, (first, last) in enumerate(LINES[number]):
        parts.extend(lines[first-1:last])
        if number in STD and i == 0:
            parts.append("instance : DecidableEq Currency := inferInstanceAs (DecidableEq Int)\n")
        if number in STD and i == 1:
            parts.append(STD[number])
    return "".join(parts)


def lean(exe, libs, args, src=None):
    env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": str(libs)}
    proc = subprocess.run([exe, "--trust=0", *args], input=src, text=True, capture_output=True, env=env)
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)
    return proc.stdout


def evaluate(exe, libs, decls, expressions):
    code = decls + "\n" + "\n".join("#eval " + expression for expression in expressions)
    output = lean(exe, libs, ["--stdin"], code)
    if "sorryAx" in output:
        raise RuntimeError("The evaluated code depends on an unfinished proof")
    answers = [json.loads(row) for row in output.splitlines() if row.startswith("[")]
    if len(answers) != len(expressions) or any(not x for x in answers):
        raise RuntimeError(f"Incomplete result: {answers!r}")
    return answers



EXCHANGE_PROOF = """
import TaxLaw.Exchanges
import Section1031

-- Compare the two implementations at the same numeric inputs. In the
-- tax application, use net cash paid or cash received, one at a time.
def exchangeInput (b replacement paid received : Nat) : PropertyExchange :=
  let original : Int := (replacement : Int)+(received : Int)-(paid : Int)
  ⟨2025,.Single,⟨(b : Int),original⟩,
    ⟨0,(replacement : Int)⟩,(paid : Int),(received : Int)⟩

def toInt (x : Common.Basic.Currency) : Int := x

theorem realized_difference (b replacement paid received : Nat) :
    toInt (calculateGainRealized (exchangeInput b replacement paid received)) -
      (TaxLaw.Disposition.compute ⟨replacement,received,b+paid⟩ true).realized = (paid : Int) := by
  change ((replacement : Int) + received - b) -
    ((replacement : Int) + received - (↑(b+paid) : Int)) = (paid : Int)
  omega

#print axioms realized_difference
"""


def check_exchange(current_lean, libs, base, scratch):
    # Compile the entire foreign module once with the same compiler as
    # the local code so that this proof can import both original modules.
    out = scratch / "current"
    original = base / "TaxCode/Section1031.lean"
    out.mkdir()
    lean(current_lean, out, ["--root", original.parent, "-o", out / "Section1031.olean", original])
    evidence = lean(current_lean, os.pathsep.join((str(out),str(libs))), ["--stdin"], EXCHANGE_PROOF)
    if "realized_difference" not in evidence or "sorryAx" in evidence:
        raise RuntimeError(evidence)


def compare(project, other, current_lean, external_lean, scratch):
    for exe, version in ((current_lean, '4.35.0'), (external_lean, '4.27.0-rc1')):
        actual = subprocess.check_output([exe, '--version'], text=True)
        if f'version {version},' not in actual:
            raise ValueError(f'Expected Lean {version}, got {actual.strip()}')
    base = other / "src"
    modules = {n: base / "TaxCode" / f"Section{n}.lean" for n in EXTERNAL}
    lines = {n: verify(p, str(n)) for n, p in modules.items()}
    common = base / "Common/Basic.lean"
    verify(common, "common")
    for original in (common, modules[63], modules[1031], modules[1221]):
        compiled = (scratch / original.relative_to(base)).with_suffix(".olean")
        compiled.parent.mkdir(exist_ok=True)
        lean(external_lean, scratch, ["--root", base, "-o", compiled, original])
    check_exchange(current_lean,project / ".lake/build/lib/lean",base,scratch)
    tests = cases()
    local_inputs = [left for values in tests.values() for _, left, _ in values]
    ours = iter(evaluate(current_lean, project / ".lake/build/lib/lean", LOCAL, local_inputs))
    for number, group in tests.items():
        content = (extracted(lines[number],number) if number in LINES
                   else f"import TaxCode.Section{number}\n")
        inputs = [right for _, _, right in group]
        outputs = evaluate(external_lean, scratch, content + "\n" + EXTERNAL[number], inputs)
        for (details, _, _), theirs in zip(group, outputs, strict=True):
            local = next(ours)
            result = {"section": number, "case": details, "local": local, "external": theirs}
            if number == 1012:
                amended, prior = local
                result.update(local=[amended], local_prior=[prior])
            yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("project", "external", "lean", "external_lean", "scratch"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    args.scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        report = list(compare(args.project.resolve(), args.external.resolve(), args.lean.resolve(),
                              args.external_lean.resolve(), Path(tmp).resolve()))
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
