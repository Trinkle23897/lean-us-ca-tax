import TaxLaw.OperationControls
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open DrinkTaxes
structure WineBond where
  highestInventoryAndTransitTaxDollarsAfterCredit : Nat
  qualifiedSmallPeriodForAllInventory : Bool
  supplementalRequiredForDeferralDollars : Nat
  properFormAndSurety : Bool
  postedDollars : Nat
def ceiling (liability : Nat) := if liability>250000 then 100000 else 50000
def wineBond (m : Nat) := min (ceiling m) (max 1000 m)
theorem over_threshold (d : Nat) (x : d>250000) : wineBond d=100000 := by
  unfold wineBond ceiling; split <;> omega
def amountNeeded (x : WineBond) :=
 if x.qualifiedSmallPeriodForAllInventory then 0
 else wineBond x.highestInventoryAndTransitTaxDollarsAfterCredit+x.supplementalRequiredForDeferralDollars
def covered (x : WineBond) :=
 x.qualifiedSmallPeriodForAllInventory || (x.properFormAndSurety && amountNeeded x≤x.postedDollars)
inductive WineUse where
  | consumption | interbond | interbondDistillery
  | exportOrOther5362c1Through6 | experimentalAnalysisOrGovernmentC7Through9
  | unfitProductD
  deriving DecidableEq
def movement (k : WineUse) (bp : Nat) (willBeForBeverageCompounding : Bool) : Effect × Bool :=
 match k with
 | .consumption => (.noSpecialTreatment,false)
 | .interbondDistillery => (.withoutPayment,true)
 | .interbond | .exportOrOther5362c1Through6 => (.withoutPayment,false)
 | .experimentalAnalysisOrGovernmentC7Through9 => (.freeOfTax,false)
 | .unfitProductD => (if bp≤2100 && !willBeForBeverageCompounding then .freeOfTax else .noSpecialTreatment,false)
def wineLoss (q : Loss) :=
 let loss := if q.type==.unexplainedBottled then {q with type:=.other} else q
 min (relieved loss) (q.paidOrAccrued-q.reimbursedForTax)
theorem no_reimburse (p : Loss) (h : p.reimbursedForTax≥p.paidOrAccrued) :
 wineLoss p=0 := by simp [wineLoss,Nat.sub_eq_zero_of_le h]
def cellar : Article "US:5351" :=
  ⟨onFacts (fun p : Bool × Bool × Bool × WineBond =>
    let (untaxedListedActivity,exempt5042,approvedApplication,b) := p
    untaxedListedActivity && !exempt5042 && !(approvedApplication && covered b))⟩
def paidPlant : Article "US:5352" :=
  ⟨expected "Tax-paid wine bottling or packaging requires prior application and permission."⟩
def warehouse : Article "US:5353" :=
  ⟨grant "Responsible warehouse duly authorized with proprietor and surety consent. Proprietor stays responsible for operations and tax."⟩
def cellarBond : Article "US:5354" :=
  ⟨onFacts (fun b : WineBond => (amountNeeded b,covered b))⟩
def cellarException : Article "US:5355" :=
  ⟨onFacts DrinkTaxes.deemed⟩
def details : Article "US:5356" :=
  ⟨expected "Disclose location and extent, permitted uses and required premises details."⟩
def secure : Article "US:5357" :=
  ⟨expected "Revenue security requirements include noncontiguous portions of premises."⟩
def returnOfWine : Article "US:5361" :=
  ⟨wineRecovery.rule⟩
def wineExit : Article "US:5362" :=
  ⟨direct (fun q : Bool × WineUse × Nat × Bool => q.1)
   (fun (_untaxedAndAllRegulationsSatisfied,k,b,beverage) =>
      let (effect,plant) := movement k b beverage
      (effect,if plant then some "No sale as wine. Continue liability until used in spirits product." else none))⟩
def paidOperations : Article "US:5363" :=
  ⟨grant "Eligible tax-paid mixing by bottling proprietor subject to kind and taxable-grade requirements."⟩
def naturalImports : Article "US:5364" :=
  ⟨grant "Qualified natural wine transferred in bulk from customs to bonded cellar without payment."⟩
def separateOperations : Article "US:5365" :=
  ⟨expected "Secretary may require segregation of operations necessary to protect revenue or prevent confusion."⟩
def inspectWine : Article "US:5366" :=
  ⟨expected "Secretary may require necessary supervision of cellar or bottling operations."⟩
def wineRecords : Article "US:5367" :=
  ⟨expected "Proprietor must keep prescribed records and file returns."⟩
def identifyWine : Article "US:5368" :=
  ⟨expected "Wine and wine spirits subject to prescribed security, measurement and identification."⟩
def inventory : Article "US:5369" :=
  ⟨expected "Proprietor must take and report prescribed inventories."⟩
def bondedWineLost : Article "US:5370" :=
  ⟨onFacts wineLoss⟩
def recompense : Article "US:5371" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (authorizedRelief,tax,recompense) := q; min authorizedRelief (tax-recompense))⟩
def sampling : Article "US:5372" :=
  ⟨grant "Eligible bonded cellar tests and samples tax free."⟩
def wineSpiritCredit : Article "US:5373" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool =>
   let (authorizedUseTransferOrTaxPaid,allowable5008Loss,irregularUseInActualProduction,nonknowingEstablished) := q
   authorizedUseTransferOrTaxPaid + allowable5008Loss + (if nonknowingEstablished then irregularUseInActualProduction else 0))⟩
def noSecondSpirits : Article "US:5391" :=
  ⟨restriction "No section 5001 collection from bonded wine proprietor for specified use except under this subchapter."⟩
end TaxLaw.AlcoholLaw
