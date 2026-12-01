import TaxLaw.ReviewEvidence
import TaxLaw.GiftSunsets

namespace TaxLaw.ContributionEvidence
open Lean CodeConstructionLaw ReviewEvidence
open IncomeDeductionsLaw (GiftAccount payGifts)

inductive Program where
  | coast | supplies | parks
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Calendar year of the FTB contribution table. The 2026 summary
    and the detailed state-park table publish different amounts. -/
structure AnnualMinimum where
  firstReturnYear : Nat
  previousDollars : Nat
  indexPPM : Nat
  tableDollars : Nat
  detailedDollars : Nat
  actualWholeYear : Option Nat
  deriving Repr, ToJson, FromJson

def published : Program → Nat → Option AnnualMinimum
  | .coast, 2025 => some ⟨2013,250000,0,200000,200000,some 247745⟩
  | .coast, 2026 => some ⟨2013,200000,0,200000,200000,none⟩
  | .supplies, 2025 => some ⟨2012,257750,1033000,266256,266256,some 479871⟩
  | .supplies, 2026 => some ⟨2012,266256,1030000,274244,274244,none⟩
  | .parks, 2025 => some ⟨2012,322550,1033000,333194,333194,some 510171⟩
  | .parks, 2026 => some ⟨2012,333194,1030000,343190,343194,none⟩
  | _, _ => none

structure Estimate where
  year : Nat
  ftbReceivedAndForecastDollars : Option (Nat × Nat)
  subjectTo18873AsNewOrExtended : Bool
  finalReceiptsDollars : Option Nat
  deriving Repr, ToJson, FromJson

def projectedMinimum (k : Program) (m : AnnualMinimum) :=
  if k == .coast then 200000
  else IncomeDeductionsLaw.indexedGrantMinimum
    {IncomeDeductionsLaw.sampleGrantYear with previousMinimum := m.previousDollars, changeFactorPPM := m.indexPPM}

def amountMatters (y a b : Nat) := decide (y < a) != decide (y < b)

theorem park_disagreement (y : Nat) :
    amountMatters y 343190 343194 ↔ 343190 ≤ y ∧ y ≤ 343193 := by
  simp only [amountMatters]
  by_cases a : y < 343190 <;> by_cases b : y < 343194 <;> simp [a,b] <;> omega

def minimum (k : Program) (x : Estimate) : List (Norm Effect) :=
  match published k x.year with
  | none => [clause True False (.missing "Year-specific published minimum and operative dates.")]
  | some m =>
    let threshold := projectedMinimum k m
    let estimate := x.ftbReceivedAndForecastDollars.map (fun (a,b) => a+b)
    let actual := x.finalReceiptsDollars.orElse fun _ => m.actualWholeYear
    let floorApplies := x.subjectTo18873AsNewOrExtended && x.year ≥ m.firstReturnYear+2
    let disputed := estimate.any (fun a => amountMatters a m.tableDollars m.detailedDollars)
    let low := estimate.any (· < m.tableDollars)
    [clause True False (.units "first FTB return year" m.firstReturnYear),
     clause True False (.units "dollars under fixed or preceding-year computation" threshold),
     clause True False (.units "FTB annual detail minimum in dollars" m.detailedDollars),
     clause (k == .supplies) False (.finding "Prior-year index matches the published minimum despite the repeated year in §18898(c)(1)"
       (threshold == m.detailedDollars)),
     clause (m.tableDollars != m.detailedDollars) False
       (.conflict "FTB summary and detailed table differ on the park fund minimum."),
     clause estimate.isNone False (.missing "FTB actual-to-date plus remaining forecast for its determination."),
     clause disputed False (.conflict "The publication difference changes the early repeal result."),
     clause estimate.isSome disputed (.finding "Article estimate test fails" low),
     clause (low && !disputed) False (if k == .parks
       then .finding "Article repealed for tax years beginning on or after January 1 of the test year" true
       else .finding "Inoperative for tax years beginning from January 1 and repealed December 1 of the test year" true),
     clause floorApplies actual.isNone (.finding "Actual receipts reach the §18873(c)(2) minimum"
       (actual.any (· ≥ 250000))),
     clause (floorApplies && actual.isNone) False (.missing "Actual full-year contributions."),
     clause (floorApplies && actual.any (fun a => amountMatters a 250000 m.tableDollars)) False
       (.conflict "The general and article thresholds give different comparisons at actual receipts. FTB tests the article against its estimate."),
     clause (x.finalReceiptsDollars.isSome && m.actualWholeYear.isSome &&
       x.finalReceiptsDollars != m.actualWholeYear) False
       (.conflict "The supplied year-end receipts differ from FTB's published total.")]

def trial (k : Program) : Estimate := ⟨2025,some (225000,24999),k != .parks,none⟩

theorem published_and_recomputed :
    (published .supplies 2025).map (projectedMinimum .supplies) = some 266256 ∧
    (published .parks 2026).map (projectedMinimum .parks) = some 343190 ∧
    ((minimum .coast (trial .coast)).map judge)[7]? =
      some (.enacted (.finding "Article estimate test fails" false)) ∧
    ((minimum .coast (trial .coast)).map judge)[9]? =
      some (.enacted (.finding "Actual receipts reach the §18873(c)(2) minimum" false)) :=
  by decide +kernel

structure Posting where
  filing : GiftAccount
  postedInOrderCents : Option (List Nat)
  approved : Bool
  deriving Repr, ToJson, FromJson

def reconciles (s : IncomeDeductionsLaw.Allocation) (c : List Nat) :=
  c.length == s.numerators.length && c.sum == 100*s.totalPaid &&
    (s.numerators.zip c).all (fun (n,a) => 100*n == a*s.denominator)

def allocation (x : Posting) : List (Norm Effect) :=
  match payGifts x.filing with
  | none => [clause True False (.missing "Validate filing, designations, available balance and senior elections.")]
  | some s =>
    let short := s.accepted.length > 1 && s.totalPaid < s.denominator
    let checked := x.approved && x.postedInOrderCents.any (reconciles s)
    [clause short False (.duty "Allocate the available amount among the designations pro rata."),
     clause (short && (!x.approved || x.postedInOrderCents.isNone)) False (.missing "Approved actual postings."),
     clause (short && x.approved && x.postedInOrderCents.isSome && !checked) False
       (.conflict "Posting differs from exact statutory shares. Resolve official rounding or allocations."),
     clause (short && checked) False (.units "approved total allocated in cents" (100*s.totalPaid))] ++
      s.numerators.map fun n => clause short False (.ratio (100*n) s.denominator)

def underfunded : Posting :=
  ⟨⟨⟨[⟨.parks,260⟩,⟨.wildlife,140⟩],false,0⟩,none,299,true,false⟩,some [19435,10465],true⟩

theorem exact_posting :
    ((allocation underfunded).map judge)[3]? = some (.enacted (.units "approved total allocated in cents" 29900)) ∧
    ((allocation {underfunded with postedInOrderCents := some [19400,10500]}).map judge)[3]? = some .unmet :=
  by decide +kernel

end TaxLaw.ContributionEvidence
