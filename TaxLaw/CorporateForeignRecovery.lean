import TaxLaw.TaxErrorMitigation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Before and after reducing allowable deductions by the excluded
    amount, with prior recoveries, carryovers and §1314(a) adjustments. -/
structure RecoveryTaxBase where
  year : Nat
  taxable : Nat
  recomputed : Nat
  credits : Nat
  creditsAfter : Nat
  otherTaxDifference : Int
  deriving Repr, ToJson, FromJson

def recoveryTaxChange (p : RecoveryTaxBase) : Int :=
  let start := Markets.scaled p.taxable 21 100-p.credits
  let after := Markets.scaled p.recomputed 21 100-p.creditsAfter
  (after : Int)-start+p.otherTaxDifference

structure RestoredProperty where
  domesticBothYears11Or801 : Bool
  electionForLoss : Bool
  qualifyingForeignTaking : Bool
  deductibleOrCapitalLoss : Nat
  priorAllRecoveries : Nat
  cash : Nat
  receiptValue : Nat
  lifeLiabilityRelease : Nat
  restoredInterestFromTaking : Nat
  interestWasCapitalLossOr166Debt : Bool
  debtInstrumentReceived : Bool
  section1033Nonrecognition : Nat
  reducedReceiptBasisBy : Nat
  prior : List RecoveryTaxBase
  changedFTCChoice : Bool
  adjustment27 : Int
  adjustment38 : Int
  adjustment172 : Int
  adjustment1212 : Int
  otherChanges : Int
  periodsAmountsAndBasisAllocationVerified : Bool
  deriving Repr, ToJson, FromJson

def restoredValue (p : RestoredProperty) :=
  if p.interestWasCapitalLossOr166Debt then p.restoredInterestFromTaking else 0

def totalRecovery (p : RestoredProperty) :=
  p.cash+p.receiptValue+p.lifeLiabilityRelease+restoredValue p

def priorRecomputation (p : RestoredProperty) :=
  (p.prior.map recoveryTaxChange).sum.toNat

structure ForeignRecovery where
  exempt : Nat
  currentGain : Nat
  deferred : Nat
  earlierIncrease : Nat
  receivedBasis : Nat
  deriving Repr, DecidableEq, ToJson

def recoupLoss (p : RestoredProperty) : Option ForeignRecovery := do
  let priorYears := p.prior.map (·.year)
  guard (p.domesticBothYears11Or801 && p.electionForLoss && p.qualifyingForeignTaking &&
    p.periodsAmountsAndBasisAllocationVerified && priorYears.eraseDups == priorYears &&
    priorYears.all (fun n => n<2025))
  let propertyValue := p.receiptValue+restoredValue p
  let f : Elections.ForeignSeizure :=
    ⟨true,true,p.cash+propertyValue,p.lifeLiabilityRelease,p.priorAllRecoveries,
      p.deductibleOrCapitalLoss,priorRecomputation p⟩
  let (excluded,gain,extra) := Elections.expropriation f
  guard (p.section1033Nonrecognition ≤ gain &&
    p.reducedReceiptBasisBy ≤ min propertyValue p.section1033Nonrecognition &&
    (p.cash + p.lifeLiabilityRelease > 0 || p.reducedReceiptBasisBy == p.section1033Nonrecognition) &&
    (excluded == 0 || !priorYears.isEmpty))
  return ⟨excluded,gain-p.section1033Nonrecognition,p.section1033Nonrecognition,
    extra,propertyValue-p.reducedReceiptBasisBy⟩

def foreignRecoveryRows (p : RestoredProperty) : TradeRows :=
  let r := recoupLoss p
  let v := r.getD ⟨0,0,0,0,0⟩
  let ok := r.isSome
  let restored := ok && restoredValue p>0
  [[valueIf ok (totalRecovery p),checkIf (p.electionForLoss && !ok) "Verify both years, recomputation and §1033 allocation"],
   [traceIf p.electionForLoss "Bind subsequent recoveries of same loss"],
   [valueIf p.qualifyingForeignTaking p.deductibleOrCapitalLoss],
   [valueIf ok (p.cash+p.receiptValue+restoredValue p)],[valueIf ok p.lifeLiabilityRelease],
   [valueIf ok v.exempt,valueIf ok v.earlierIncrease],
   valueIf ok v.earlierIncrease :: p.prior.map (fun y => valueIf ok (recoveryTaxChange y)),
   [traceIf (ok && p.changedFTCChoice) "Allow changed foreign credit choice"],
   [ratioIf ok 21 100],[valueIf ok v.currentGain,valueIf ok v.deferred],
   [valueIf ok v.receivedBasis],[valueIf restored (restoredValue p)],
   [traceIf restored "Interest worthless through foreign taking"],
   [traceIf restored "Capital loss or deductible bad debt"],[valueIf restored (restoredValue p)],
   [valueIf (ok && p.debtInstrumentReceived) 0],
   [traceIf ok "Adjust recovery and succeeding years"],
   [valueIf ok p.adjustment27],[valueIf ok p.adjustment38],
   [valueIf ok p.adjustment172],[valueIf ok p.adjustment1212],[valueIf ok p.otherChanges],
   [countIf ok p.prior.length]]

def recoveredDebt : RestoredProperty :=
  ⟨true,true,true,500000,200000,0,330000,0,10000,true,true,32000,32000,
    [⟨2022,0,300000,0,3000,0⟩],true,-3000,0,0,0,0,true⟩

theorem loss_recovered_at_current_rate :
    recoupLoss recoveredDebt = some ⟨300000,8000,32000,60000,308000⟩ := by decide +kernel

theorem foreign_recovery_conserves (p : Elections.ForeignSeizure) :
    (Elections.expropriation p).1+(Elections.expropriation p).2.1 =
      p.cashPlusReceiptValue+p.life807Release := by
  simp only [Elections.expropriation]
  omega

inductive ExpropriationQuestion where
  | loss (facts : RestoredProperty)
  deriving Repr, ToJson, FromJson

def recoveredPropertyPlan : ExpropriationQuestion → Plan TradeEffect
  | .loss x => ⟨"US:1351",foreignRecoveryRows x⟩

abbrev recoveredPropertyRule := readPlan recoveredPropertyPlan
theorem recoveredProperty_cases (k : String) (x : ExpropriationQuestion) (v : Judgments TradeEffect) :
    resolve (recoveredPropertyRule k) x = some v ↔ permits (recoveredPropertyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
