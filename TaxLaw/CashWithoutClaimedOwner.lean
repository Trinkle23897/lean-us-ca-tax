import TaxLaw.RegionalAgencyRights
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive MediumOfExchange where
  | dollars | foreignCurrency | bearerObligation | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CashLot where
  medium : MediumOfExchange
  faceCents : Nat
  fairMarketCents : Nat
  frequentlyUsedIllegally : Bool
  specifiedByFTBRegulation : Bool
  deriving Repr, ToJson, FromJson
def otherCashEquivalent (c : CashLot) :=
  c.medium == .other && c.frequentlyUsedIllegally && c.specifiedByFTBRegulation
def cashEquivalent (c : CashLot) :=
  c.medium == .foreignCurrency || c.medium == .bearerObligation || otherCashEquivalent c
def presumptiveCashCents (c : CashLot) :=
  if c.medium == .dollars || c.medium == .bearerObligation then c.faceCents
  else if cashEquivalent c then c.fairMarketCents else 0
-- Aggregate only cash subject to the same claim of ownership.
structure UnclaimedCash where
  possession : Date
  taxableYearStart : Date
  taxableYearEnd : Date
  individualInPhysicalPossession : Bool
  claimedAsOwn : Bool
  claimedAsAnotherPersons : Bool
  ftbCanReadilyIdentify : Bool
  allegedOwnerAcknowledges : Bool
  lots : List CashLot
  assessmentUnderPresumption : Option Date
  abatedOn : Option Date
  replacementAssessmentAgainstOwner : Option Date
  deriving Repr, ToJson, FromJson
def presumptiveAmount (q : UnclaimedCash) := (q.lots.map presumptiveCashCents).sum
def identifiedOwner (q : UnclaimedCash) :=
  q.claimedAsAnotherPersons && q.ftbCanReadilyIdentify && q.allegedOwnerAcknowledges
def presumeGrossAndJeopardy (q : UnclaimedCash) :=
  q.possession.valid && q.individualInPhysicalPossession && presumptiveAmount q > 1000000 &&
    !q.claimedAsOwn && !identifiedOwner q
theorem ownership_rebuts_cash_presumption (q : UnclaimedCash)
    (h : q.claimedAsOwn ∨ identifiedOwner q) : presumeGrossAndJeopardy q = false := by
  rcases h with a | b
  · simp [presumeGrossAndJeopardy,a]
  · simp [presumeGrossAndJeopardy,b]
def assessmentOnCash (q : UnclaimedCash) :=
  presumeGrossAndJeopardy q && q.assessmentUnderPresumption.any (fun d =>
    d.valid && q.possession.stamp ≤ d.stamp)
def ownerTakesAssessment (q : UnclaimedCash) :=
  assessmentOnCash q && q.abatedOn.any (fun a => a.valid &&
      q.assessmentUnderPresumption.any (fun d => d.stamp ≤ a.stamp) &&
      q.replacementAssessmentAgainstOwner.any (fun r => r.valid && a.stamp ≤ r.stamp))
-- California Constitution, article XIII, §36(f), propositions 30 and 55.
def highest17041BP (year : Nat) : Option Nat :=
  if 2012 ≤ year && year ≤ 2030 then some 1230 else none
def maximum17041BP (q : UnclaimedCash) : Option Nat := do
  let first := q.taxableYearStart
  guard (first.valid && q.taxableYearEnd.valid &&
    first.stamp ≤ q.possession.stamp && q.possession.stamp ≤ q.taxableYearEnd.stamp)
  highest17041BP first.year
def taxableCashRows (src : String) (q : UnclaimedCash) : Plan RegionalEffect :=
  let amount := presumptiveAmount q
  let prima := presumeGrossAndJeopardy q
  let result := assessmentOnCash q
  let rate := maximum17041BP q
  let replaced := ownerTakesAssessment q
  let anyEq := q.lots.any cashEquivalent
  let other := q.lots.any otherCashEquivalent
  let bearer := q.lots.any (fun x => x.medium == .bearerObligation)
  let equivalentFMV (x : CashLot) := cashEquivalent x && x.medium != .bearerObligation
  let valued (f : CashLot → Bool) := ((q.lots.filter f).map presumptiveCashCents).sum
  ⟨src,[
    regionalRow prima "For §§19081–19082 presume gross income of a single individual in the year of possession and collection jeopardy from delay.",
    regionalRow q.claimedAsOwn "The possessor claims ownership, defeating the statutory presumption.",
    regionalRow (identifiedOwner q) "Identified and acknowledging owner defeats the statutory presumption.",
    regionalRow result "Use the special taxable-income, rate and taxpayer rules for the resulting assessment.",
    regionalRow result "Entire cash amount is taxable income for the year of possession." ++ regionalAmount result amount,
    [clause result False (.instruction "Use the maximum §17041 rate including the constitutional increase applicable to this taxable year."),
     clause (result && rate.isSome) False (.percent (rate.getD 0) 100),
     clause (result && rate.isSome) False (regionalMoney ((amount : Rat) * (rate.getD 0) / 10000)),
     clause (result && rate.isNone) False (.review "Verify the taxable year of possession and its highest §17041 rate.")],
    [clause result replaced (.instruction "Only for this cash and Chapters 4 and 5, treat the possessor as taxpayer.")],
    [clause replaced False (.instruction "For liens, levies and collection relate the owner's replacement assessment back to the original."),
     clause replaced False (.begins (q.assessmentUnderPresumption.getD q.possession)),
     clause (result && q.replacementAssessmentAgainstOwner.isSome && !replaced) False
       (.review "Confirm abatement, the replacement assessment and chronology.")],
    regionalRow true "Apply the definitions to the cash in physical possession.",
    regionalAmount true amount,
    regionalAmount anyEq (valued cashEquivalent),
    regionalRow (q.lots.any (fun x => x.medium == .foreignCurrency)) "Include foreign currency.",
    regionalRow bearer "Include any bearer obligation.",
    regionalRow other "Another exchange medium qualifies only when both statutory conditions hold.",
    regionalRow other "Its type is frequently used in illegal activities.",
    regionalRow other "FTB regulations specify it as a cash equivalent.",
    regionalRow anyEq "Value equivalent holdings according to instrument type.",
    regionalRow bearer "Take bearer obligations at face." ++ regionalAmount bearer (valued (fun x => x.medium == .bearerObligation)),
    regionalRow (q.lots.any equivalentFMV) "Take other equivalents at fair market value." ++
      regionalAmount (q.lots.any equivalentFMV) (valued equivalentFMV) ]⟩
def unidentifiedCash : UnclaimedCash :=
  ⟨⟨2025,6,3⟩,⟨2025,1,1⟩,⟨2025,12,31⟩,true,false,true,true,false,
    [⟨.bearerObligation,1000000,900000,false,false⟩,⟨.foreignCurrency,10,1,false,false⟩,
     ⟨.other,1000,2000,true,false⟩],
    some ⟨2025,6,4⟩,some ⟨2025,7,31⟩,some ⟨2025,8,1⟩⟩
theorem cash_just_above_threshold :
    let q := unidentifiedCash
    presumeGrossAndJeopardy q ∧ ¬presumeGrossAndJeopardy {q with lots := q.lots.take 1} ∧
    ¬presumeGrossAndJeopardy {q with allegedOwnerAcknowledges := true} ∧
    claimAt (decidePlan (taxableCashRows "19093" q)) 5 2 = some (.enacted (.fractionalCents 123000123 1000)) ∧
    claimAt (decidePlan (taxableCashRows "19093" q)) 7 1 = some (.enacted (.begins ⟨2025,6,4⟩)) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
