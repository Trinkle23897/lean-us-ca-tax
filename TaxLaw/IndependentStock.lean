import TaxLaw.CheckFederalStockExclusion

namespace TaxLaw.IndependentStock

open StatutoryCheck CheckFederalStockExclusion CheckFederalStartupGains

/-- Half cents. Take the basis limb and add any unused dollar limb in excess. -/
def perIssuer (s : Year) (basis : Nat) : Nat :=
  let dollars := if s.taxpayer.separate then 5000000 else 10000000
  let basisLimb := 2 * (basis * 10)
  basisLimb + (dollars * 200 - s.aggregatePriorUseHalfCents - basisLimb)

theorem available_gain (s : Year) (basis : Nat) :
    limit s basis = perIssuer s basis := by
  simp only [limit, perIssuer]
  split <;> omega

/-- Compute the 28% Rate Gain Worksheet from each amount excluded on
    Form 8949. Retain the fractional units of the original Annual record. -/
def scheduleD (joint : Bool) (maximum gross : Nat) (r : Rates) : Annual :=
  let at50 := r.half * 50
  let at60 := r.zone * 60
  let at75 := r.threeQuarters * 75
  let at100 := r.full * 100
  let worksheet := at50 + 2 * at60 / 3 + at75 / 3
  let excluded := at50 + at60 + at75 + at100
  let used := (excluded + worksheet) / 100
  ⟨maximum, r, if joint then used else 2 * used, excluded, worksheet,
   2 * gross - used, (excluded - at100) * 7⟩

theorem line18_and_6251 (joint : Bool) (maximum gross : Nat) (r : Rates) :
    assessment joint maximum gross r = scheduleD joint maximum gross r := by
  cases joint <;> simp [assessment, scheduleD, Rates.total] <;> omega

def annual (s : Year) : Outcome Result :=
  match s.lots.mapM analyze with
  | none => .needs periods
  | some lots =>
    let total := sums lots
    let maximum := perIssuer s total.adjustedOriginalCents
    match allocate s.documentedAllocationHalfCents maximum total.gain with
    | none => .needs ceiling
    | some r =>
      .ordinary (.exclusion (scheduleD s.taxpayer.jointReturn maximum total.totalRecognizedCents r))

theorem filing (s : Year) : results s = annual s := by
  simp only [results, annual, aggregate, sum_columns, available_gain, line18_and_6251]
  cases s.lots.mapM analyze <;> rfl

def predict : Facts → Outcome Result
  | .sale s =>
    if corporate s.taxpayer then .outside
    else if complete s then (if mayClaim s then annual s else .outside)
    else .needs records
  | .issue q d =>
    if d.valid2025 then
      let first := q.corporation.date.stamp
      match CheckFederalIssuer.test q d with
      | none => .needs periods
      | some accepted =>
        let millions := if first < 20250705 then 50 else 75
        .special (.issueReview (millions * 100000000) (first + 20000) accepted)
    else .needs records

theorem all_facts (x : Facts) : exclude.run x = predict x := by
  change run x = predict x
  cases x with
  | sale s =>
    cases h : complete s <;> cases p : mayClaim s <;> simp [run, predict, h, p, filing]
  | issue q d =>
    have cap : 100 * QSBS.assetsLimit q.corporation.date =
        (if q.corporation.date.stamp < 20250705 then 50 else 75) * 100000000 := by
      unfold QSBS.assetsLimit
      split <;> split <;> omega
    cases h : d.valid2025 <;> cases k : CheckFederalIssuer.test q d <;> simp [run, predict, h, k, cap]

private def septemberSale (day : Nat) : Year :=
  let date : California.Date := ⟨2010,9,day⟩
  let record := CheckFederalIssuer.founderIssue
  let issuer := {record with
    corporation := {record.corporation with date := date},
    periods := [⟨⟨2025,12,31⟩,.domesticC,false,date,[(.ordinaryActivity .other,10000000)],[],0⟩]}
  let lot := {founder with stock := {founder.stock with issued := issuer}, proceedsCents := 1210000000}
  {founders with lots := [lot], aggregatePriorUseHalfCents := 0}

theorem september_cutoff :
    run (.sale (septemberSale 27)) =
      .ordinary (.exclusion ⟨2000000000,⟨0,0,2000000000,0⟩,2000000000,
        150000000000,50000000000,400000000,1050000000000⟩) ∧
    run (.sale (septemberSale 28)) =
      .ordinary (.exclusion ⟨2000000000,⟨0,0,0,2000000000⟩,2000000000,
        200000000000,0,400000000,0⟩) := by decide +kernel

/-- Same issuer, one ordinary purchase from a related holder, above 2% of
    related stock but below 2% of all stock. Amount paid equals market value. -/
def withPurchase (paidCents : Nat) : Year :=
  let p : QSBS.Purchase := ⟨⟨2015,12,31⟩,paidCents,paidCents,true,100000000,20000000,.ordinary⟩
  let firm := { founder.stock.issued.corporation with
    beforeIncludingPredecessors := [[⟨[],0,100000000,0,0⟩]],
    immediatelyAfter := [⟨[],10000000,100000000,0,0⟩] }
  let period : CheckFederalIssuer.Period :=
    ⟨⟨2025,12,31⟩,.domesticC,false,⟨2010,1,1⟩,[(.ordinaryActivity .other,110000000)],[],0⟩
  let issue := { founder.stock.issued with
    corporation := firm, periods := [period],
    purchases := [p], openingOutstandingValueCents := 100000000 }
  let stock := { founder.stock with issued := issue }
  { founders with lots := [{ founder with stock := stock }], aggregatePriorUseHalfCents := 0 }

def excluded (y : Year) : Option Nat :=
  match run (.sale y) with
  | .ordinary (.exclusion a) => some a.excluded200ths
  | _ => none

theorem small_redemption :
    excluded (withPurchase 1000000) = some (10000000 * 20000) ∧
    excluded (withPurchase 1000001) = some 0 := by decide +kernel

end TaxLaw.IndependentStock
