import TaxLaw.LossResident
import TaxLaw.PassiveNet
import TaxLaw.ReadingGroup
import TaxLaw.ShareholderBasis
namespace TaxLaw.SubSLaw
open Lean
/-- §23802(f). Single business and an actively managed real-estate
    rental. Nothing else enters §469(i) modified income. This test
    runs twice in California, first with corporate net income. -/
structure RentalFilter where
 afterBasis : Nat
 risk : Nat
 passiveRealty : Bool
 active : Bool
 modifiedIncome : Nat
 deriving Repr,ToJson,FromJson
structure Allowed where
 riskDeferred : Nat
 passiveDeferred : Nat
 deducted : Nat
 deriving Repr,ToJson,DecidableEq
def cap (x : RentalFilter) :=
 if !x.passiveRealty then x.afterBasis
 else if x.active then Passive.allowance .ordinary x.modifiedIncome false else 0
def rental (x : RentalFilter) : Allowed :=
 let atRisk:=min x.afterBasis x.risk
 let use:=min atRisk (cap x)
 ⟨x.afterBasis-atRisk,atRisk-use,use⟩
def Deductions (x : RentalFilter) (v : Allowed) :=
 v.riskDeferred=x.afterBasis-x.risk ∧
 v.deducted+v.passiveDeferred+v.riskDeferred=x.afterBasis ∧
 v.deducted≤x.risk ∧ v.deducted≤cap x ∧
 (v.passiveDeferred>0 → v.deducted=cap x ∧ x.passiveRealty)
theorem loss_in_order (x : RentalFilter) (v : Allowed) :
 some (rental x)=some v ↔ Deductions x v := by
 cases v
 simp only [Deductions,rental,Option.some.injEq,Allowed.mk.injEq]
 cases h:x.passiveRealty <;>simp [cap,h] <;>omega

/-- Calendar 2025 sole resident individual shareholder. Existing firm,
    first S year, domestic, no E&P, no LIFO, no C corporation attributes
    or entity-level exception, credits, elected PTE tax, capital, carry
    or AMT difference. Adequate W-2 compensation. Gross business receipts
    >=1m. Only the two separate post-2017 qualified non-SSTB businesses.
    Current income taxes fully paid, properly deducted from active US
    income, charged to basis as nondeductible in CA. Ordinary cash
    distribution. Direct debt at par, no repayments or other debt.
    Allocation of risk, ownership, service logs and lack of other
    exceptions must be substantiated independently. -/
structure SoleS where
 election : SmallFirm.Filing
 salary : Nat
 businessProfitBeforeFranchise : Nat
 rentalLoss : Nat
 companyRisk : Nat
 memberRisk : Nat
 openingStock : Nat
 directLoan : Nat
 cash : Nat
 realtyMinutes : Nat
 otherMinutes : Nat
 firstSYearAndOnlyResidentShareholder : Bool
 twoQualifiedTradesAndActivelyManagedRental : Bool
 riskBasisAndAmountsConfirmed : Bool
 noOtherItemsOrEntityAdjustments : Bool
 deriving Repr,ToJson,FromJson
def activeCompany (x : SoleS) : RentalFilter :=
 ⟨x.rentalLoss,x.companyRisk,true,true,x.businessProfitBeforeFranchise⟩
def ownLevy (x : SoleS) :=
 (California.Enterprise.sCorporate {
  status:=.franchise,financial:=false,
  incomeBeforeSpecialDeduction:=(x.businessProfitBeforeFranchise:Int)-(rental (activeCompany x)).deducted}).toNat
def profit (ca : Bool) (x : SoleS) :=
 x.businessProfitBeforeFranchise-(if ca then 0 else ownLevy x)
def factsComplete (x : SoleS) :=
 x.firstSYearAndOnlyResidentShareholder && x.twoQualifiedTradesAndActivelyManagedRental &&
 x.riskBasisAndAmountsConfirmed && x.noOtherItemsOrEntityAdjustments &&
 x.election.taxYearBegins.stamp==20250101 && x.election.company.owners.length==1 &&
 x.election.company.owners.all (fun h=>match h.typeOf with | .individual false=>true | _=>false) &&
 x.salary≥40000 && x.salary+x.businessProfitBeforeFranchise≤190000 &&
 x.rentalLoss+ownLevy x≤x.businessProfitBeforeFranchise &&
 x.cash≤x.openingStock+profit false x &&
 30000<x.realtyMinutes && 30000<x.otherMinutes && x.realtyMinutes+x.otherMinutes≤365*24*60
def eligibleS (x : SoleS) :=
 factsComplete x && (SmallFirm.status x.election).toOption.any (·.california2025SIfContinued)
def realty (x : SoleS) :=
 Passive.meets ⟨x.realtyMinutes+x.otherMinutes,0,x.realtyMinutes,10000⟩
theorem one_person (x : SoleS) :
 realty x=true ↔ 45000<x.realtyMinutes ∧ x.otherMinutes<x.realtyMinutes := by
 simp [realty,Passive.meets,Passive.propertyService];omega
def sProperty (minutes cash : Nat) : SoleS :=
 ⟨SmallFirm.trial 15,65000,90000,30000,30000,20000,5000,20000,cash,minutes,39000,true,true,true,true⟩
end TaxLaw.SubSLaw
