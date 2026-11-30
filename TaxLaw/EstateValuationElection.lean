import TaxLaw.DeathPropertyBooks

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive EstateDestination where
  | heirs | qualifyingCharity | qualifyingSpouse
  deriving Repr, DecidableEq, FromJson, ToJson

/-- One disjoint interest. Changes due only to time and to a
    contingency are signed components of the later change in value. -/
structure SixMonthLot where
  firstDisposition : Option Date
  deathDollars : Nat
  appraisedOn : Date
  laterDollars : Nat
  onlyTime : Int
  onlyContingency : Int
  destination : EstateDestination
  deriving Repr, ToJson, FromJson

def alternateValue (x : SixMonthLot) := (x.laterDollars : Int)-x.onlyTime
def adjustedPassage (x : SixMonthLot) := alternateValue x-x.onlyContingency
def alternateLotOK (death : Date) (x : SixMonthLot) :=
  x.firstDisposition.all (fun d => d.valid && death.stamp ≤ d.stamp) &&
  x.appraisedOn == alternativeDay death x.firstDisposition && 0 ≤ alternateValue x &&
    (x.destination == .heirs || 0 ≤ adjustedPassage x)

structure ValuationChoice where
  /-- All other property at the corresponding valuations. Other
      deductions in rest apply to both measurements except duplication. -/
  rest : TransferBase
  items : List SixMonthLot
  overlapWithAlternateDeductions : Nat
  eligibleOtherDeathCreditsCents : Nat
  eligibleOtherAlternateCreditsCents : Nat
  chapter13OnEstateNetCents : Nat
  chapter13AlternateNetCents : Nat
  electedOnReturn : Bool
  allInterestsAndCreditsVerified : Bool
  deriving Repr, ToJson, FromJson

def grossAssets (x : ValuationChoice) (alt : Bool) :=
  (if alt then x.rest.grossForTax else x.rest.grossAtDeath) +
    (x.items.map (fun t => if alt then (alternateValue t).toNat else t.deathDollars)).sum
def passingTo (x : ValuationChoice) (dest : EstateDestination) (alt : Bool) :=
  ((x.items.filter (fun q => q.destination == dest)).map (fun t =>
    if alt then (adjustedPassage t).toNat else t.deathDollars)).sum
def electionDeduction (x : ValuationChoice) (alt : Bool) :=
  (x.rest.allowableDeductions.sum - if alt then x.overlapWithAlternateDeductions else 0) +
    passingTo x .qualifyingCharity alt + passingTo x .qualifyingSpouse alt
def fullElectionBase (x : ValuationChoice) (alt : Bool) : TransferBase :=
  {x.rest with
    grossAtDeath := grossAssets x false
    grossForTax := grossAssets x alt
    allowableDeductions := [electionDeduction x alt]}

structure ValuationResult where
  atDeath : Valuation
  alternate : Valuation
  validElection : Bool
  chosen : UnifiedBill
  estateCentsAfterCredits : Nat
  chapter13NetCents : Nat
  deriving DecidableEq, ToJson, Repr

def decideValuation (x : ValuationChoice) : Option ValuationResult := do
  guard (x.allInterestsAndCreditsVerified && x.items.all (alternateLotOK x.rest.death) &&
    x.overlapWithAlternateDeductions ≤ x.rest.allowableDeductions.sum)
  let d ← transferBill (fullElectionBase x false)
  let l ← transferBill (fullElectionBase x true)
  let base : Valuation := ⟨grossAssets x false,d.afterUnifiedCents-x.eligibleOtherDeathCreditsCents,x.chapter13OnEstateNetCents⟩
  let alt : Valuation := ⟨grossAssets x true,l.afterUnifiedCents-x.eligibleOtherAlternateCreditsCents,x.chapter13AlternateNetCents⟩
  let e := x.rest.returnForPortability
  let elect := yes2032 x.electedOnReturn e.actualEstateDue e.completeFiled base alt
  let chosen := if elect then alt else base
  return ⟨base,alt,elect,(if elect then l else d),chosen.creditedCh11Cents,chosen.creditedCh13Cents⟩

def electSixRows (x : ValuationChoice) : List EstimateLine :=
  let t := decideValuation x
  let d := x.rest.death
  let passed := t.any (·.validElection)
  let six := later d 6
  let sold := fun (i : SixMonthLot) => i.firstDisposition.any (fun b => b.stamp ≤ six.stamp)
  let gifts := x.items.filter (fun i => i.destination != .heirs)
  let reference := x.rest.returnForPortability
  [baseLine t.isSome (grossAssets x passed) ++
    missingEstimate t.isNone "Review the dates, whole-estate appraisals, deductions and credit computations.",
   numbers passed (x.items.filter sold).length ++
    ((x.items.filter sold).flatMap fun i => quarterDate passed i.appraisedOn),
   quarterDate passed six ++ numbers passed (x.items.filter (fun z => !sold z)).length,
   baseLine passed (x.items.map (fun i => (alternateValue i).toNat)).sum,
   baseLine passed x.overlapWithAlternateDeductions,baseLine passed (passingTo x .qualifyingCharity true),
   baseLine passed (passingTo x .qualifyingSpouse true),
   baseLine passed (gifts.map (fun i => (adjustedPassage i).toNat)).sum,
   taxLine (t.any (fun y => reducedBoth y.atDeath y.alternate)) "Both measures decrease.",
   baseLine t.isSome (grossAssets x false) ++ baseLine t.isSome (grossAssets x true),
   installmentLine t.isSome ((t.map fun u => u.atDeath.creditedCh11Cents+u.atDeath.creditedCh13Cents).getD 0) ++
    installmentLine t.isSome ((t.map fun u => u.alternate.creditedCh11Cents+u.alternate.creditedCh13Cents).getD 0),
   taxLine passed "Return election is irrevocable.",quarterDate t.isSome (later reference.actualEstateDue 12)]

def compareDeathValuesRule (k : String) (x : ValuationChoice) : Option (Resolution ValuationResult) := do
  guard (k == "US:2032")
  let t ← decideValuation x
  return .onlyWhen true t t
theorem compareDeathValues_cases (k : String) (x : ValuationChoice) (z : ValuationResult) :
    resolve (compareDeathValuesRule k) x = some z ↔ permits (compareDeathValuesRule k) x z :=
  prescribed_effect _ _ _

def marketAtSix (passesToSpouse : Bool) : ValuationChoice :=
  let prices : SixMonthLot := ⟨some ⟨2025,5,15⟩,2000000,⟨2025,5,15⟩,1200000,0,0,
    if passesToSpouse then .qualifyingSpouse else .heirs⟩
  ⟨domesticTransfer 2025 14200000,[prices],0,0,0,0,0,true,true⟩
def selectedValues (q : ValuationChoice) :=
  (decideValuation q).map (fun t => (t.validElection,t.atDeath.gross,t.alternate.gross,t.estateCentsAfterCredits))
set_option maxRecDepth 32000 in
theorem decrease_of_gross_alone :
    selectedValues (marketAtSix false) = some (true,16200000,15400000,56400000) ∧
    selectedValues (marketAtSix true) = some (false,16200000,15400000,8400000) ∧
    selectedValues {marketAtSix false with chapter13AlternateNetCents := 32000000} =
      some (false,16200000,15400000,88400000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
