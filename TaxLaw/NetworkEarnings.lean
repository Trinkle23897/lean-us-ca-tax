import TaxLaw.DuplicateReturns
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure SideBusiness where
  household : Personal.Input
  payor : Network
  deductibleBusinessCosts : Nat
  receiptsOneTradeNoPersonalPaymentsBackupWithholdingOrExceptions : Bool
  deriving Repr,ToJson,FromJson
structure Fees where
  usInformationReturn : Bool
  californiaInformationReturn : Bool
  driverObligation : Bool
  businessNetProfit : Nat
  netFederalIncludingSETax : Int
  netCalifornia : Int
  netBoth : Int
  deriving Repr,DecidableEq,ToJson
def net (q : SideBusiness) := q.payor.reportableGrossDollars-q.deductibleBusinessCosts
def outcome (q : SideBusiness) (r : Personal.Output) : Fees :=
  let u := r.federal.line.netTax
  let c := r.california.netTax
  ⟨federalK q.payor,stateK q.payor,appDriver q.payor,net q,u,c,u+c⟩
def compatible (x : SideBusiness) :=
  x.receiptsOneTradeNoPersonalPaymentsBackupWithholdingOrExceptions &&
     x.payor.belongsToCoveredNetwork && x.payor.count>0 &&
     x.household.selfEmployment?.any (fun j =>
       !j.treatedAsCAEmployeeNoExpenses && j.grossReceipts == x.payor.reportableGrossDollars &&
       x.deductibleBusinessCosts ≤ j.grossReceipts && (net x : Int) == x.household.base.household.seIncome)
def paidThroughPlatform (x : SideBusiness) : Except String Fees :=
  if compatible x then (Personal.calculate x.household).map (outcome x)
  else .error "Match one qualifying trade, gross and costs. No personal transfers, losses or reclassification."
theorem amount_independent (a b : SideBusiness) (x y : Fees) (same : a.household = b.household)
    (f : paidThroughPlatform a = .ok x) (g : paidThroughPlatform b = .ok y) :
    x.netBoth = y.netBoth := by
  unfold paidThroughPlatform at f g
  rw [same] at f
  split at f <;> split at g <;>
    cases eq : Personal.calculate b.household <;>
    simp [eq,Except.map,outcome] at f g <;> grind
def extraPay (n gross expenses : Nat) (driver card : Bool) : SideBusiness :=
  let h := Cases.operator .spouse (gross-expenses)
  let j := h.selfEmployment?.map (fun r => {r with grossReceipts := gross})
  ⟨{h with selfEmployment? := j},⟨true,true,driver,true,n,gross,card,true⟩,expenses,true⟩
end TaxLaw.ReturnsData
