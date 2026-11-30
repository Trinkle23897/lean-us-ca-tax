import TaxLaw.ScheduleOfUSProperty

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (IndividualElection)
structure ForeignStockBasis where
  openingAfter1059 : Nat
  inclusions : Nat
  paidWith962Election : Option Nat
  cashOtherwiseExcluded : Nat
  taxableUnder962d : Nat
  indirectTierOpening : List Nat := []
  domestic245ADeduction : Nat := 0
  alreadyReduced1059 : Nat := 0
  proceeds : Nat
  sameInterestAllowancesTierAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
structure AdjustedShares where
  increase : Nat
  cashExcluded : Nat
  gainOnCash : Nat
  ordinaryBasis : Nat
  basisForLossOnly : Nat
  dispositionGainOrLoss : Int
  chainForInclusionsOnly : List (Nat × Nat)
  deriving Repr, DecidableEq, ToJson
def revisedShares (x : ForeignStockBasis) : Option AdjustedShares := do
  guard (x.sameInterestAllowancesTierAdjustmentsVerified && x.taxableUnder962d ≤ x.cashOtherwiseExcluded &&
    x.alreadyReduced1059 ≤ x.domestic245ADeduction &&
    (x.paidWith962Election.isNone || x.domestic245ADeduction == 0))
  let added := Overseas.basisIncrease x.inclusions x.paidWith962Election
  let excluded := x.cashOtherwiseExcluded-x.taxableUnder962d
  let recalc := fun b => Overseas.lastBasis b x.inclusions excluded x.paidWith962Election
  let (basis,overflow) := recalc x.openingAfter1059
  let reduced := basis-(x.domestic245ADeduction-x.alreadyReduced1059)
  let disposition := ((x.proceeds-basis:Nat):Int) - (reduced-x.proceeds:Nat)
  return ⟨added,excluded,overflow,basis,reduced,disposition,x.indirectTierOpening.map recalc⟩
def stockBasisRows (x : ForeignStockBasis) : List Finding :=
  let r := revisedShares x
  let p := (r.map (·.chainForInclusionsOnly)).getD []
  let n := fun f => optionalAmount (r.map f)
  [n AdjustedShares.increase ++ reviewIf r.isNone "Check actual inclusions, paid §962 tax and amounts surviving §1059.",
   n AdjustedShares.cashExcluded ++ n AdjustedShares.ordinaryBasis,
   n AdjustedShares.gainOnCash,
   countIf r.isSome p.length,
   optionalAmount (p.head?.map Prod.fst),
   countIf r.isSome p.tail.length ++ optionalAmount (p.getLast?.map Prod.fst),
   instructionIf (!p.isEmpty) "Use lower-tier adjustments solely to determine §951 inclusions.",
   n AdjustedShares.basisForLossOnly ++ balanceIf r.isSome ((r.map (·.dispositionGainOrLoss)).getD 0)]
def electedShareholderRows (x : IndividualElection) : List Finding :=
  let e := (Overseas.electedBlock x).toOption
  let n := fun f => optionalAmount (e.map f)
  [n Overseas.ElectedTax.attributed ++ reviewIf e.isNone "Check annual all-CFC election, credit limits, and later distribution.",
   n Overseas.ElectedTax.beforeCredits ++ n Overseas.ElectedTax.qualifiedDeduction ++ n Overseas.ElectedTax.chapterTax,
   n Overseas.ElectedTax.grossUp ++ n Overseas.ElectedTax.creditF ++ n Overseas.ElectedTax.creditG,
   instructionIf (Overseas.chosen962 x) "Timely election for all CFCs under §1.962-2. Revocation requires consent.",
   ratioIf e.isSome 21 100 ++ instructionIf e.isSome "Single §11 rate for 2025.",
   n Overseas.ElectedTax.basisAddedIfPaid ++ n Overseas.ElectedTax.firstLaterExcludedIfPaid ++
     n Overseas.ElectedTax.firstLaterTaxableIfPaid]
def reducedForLossOnly (price : Nat) : ForeignStockBasis :=
  {openingAfter1059 := 76000,inclusions := 21000,paidWith962Election := none,cashOtherwiseExcluded := 16000,
   taxableUnder962d := 0,domestic245ADeduction := 7000,alreadyReduced1059 := 1600,proceeds := price,
   sameInterestAllowancesTierAdjustmentsVerified := true}
def afterElectionOnStock (x : IndividualElection) : Option AdjustedShares := do
  let r ← (Overseas.electedBlock x).toOption
  revisedShares ⟨1000,r.attributed,some r.chapterTax,x.laterFromThisPool,r.firstLaterTaxableIfPaid,
    [],0,0,1000,true⟩
theorem reduced_basis_cannot_create_gain :
    (revisedShares (reducedForLossOnly 80000)).map (·.dispositionGainOrLoss) = some 0 ∧
    (revisedShares (reducedForLossOnly 75000)).map (·.dispositionGainOrLoss) = some (-600) ∧
    (revisedShares (reducedForLossOnly 82000)).map (·.dispositionGainOrLoss) = some 1000 ∧
    (afterElectionOnStock (Overseas.chooseTax 14000)).map (·.ordinaryBasis) = some 1000 :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
