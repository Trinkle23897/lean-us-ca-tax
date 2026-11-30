import TaxLaw.ResaleEquipmentAndAuctions
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SalesAct
open California (Date)
deriving instance Repr,ToJson,FromJson for UseCase

/-- One named item. A valid election is irrevocable for this item.
    Agency replacement value applies only on a finding of nominal rent. -/
structure EquipmentElection where
    section6023AndSoleUseIsLeasing : Bool
    filingForFirstPeriodOrOtherApprovedManner : Bool
    firstPeriodDueDay : Nat
    electionDay : Option Nat
    grossRequiredPeriodRent : Nat
    includedUseTaxReimbursement : Nat
    agencySubstituteIfRentalNominal : Option Nat
    deriving Repr,ToJson,FromJson

def electRental (x : EquipmentElection) :=
    x.section6023AndSoleUseIsLeasing && x.filingForFirstPeriodOrOtherApprovedManner &&
     x.electionDay.any (·≤x.firstPeriodDueDay)

def rentBase (x : EquipmentElection) : Option Nat :=
    if !electRental x || x.includedUseTaxReimbursement>x.grossRequiredPeriodRent then none else
    some (measure 0 (.onlyMTELease true (x.grossRequiredPeriodRent-x.includedUseTaxReimbursement)
                           x.agencySubstituteIfRentalNominal)).1

theorem election_in_first_period (x : EquipmentElection) (n : Nat) :
    rentBase x=some n ↔ x.section6023AndSoleUseIsLeasing ∧
     x.filingForFirstPeriodOrOtherApprovedManner ∧
     (∃ a,x.electionDay=some a ∧ a≤x.firstPeriodDueDay) ∧
     x.includedUseTaxReimbursement≤x.grossRequiredPeriodRent ∧
     n=x.agencySubstituteIfRentalNominal.getD (x.grossRequiredPeriodRent-x.includedUseTaxReimbursement) := by
    cases h : x.electionDay <;> simp [rentBase,electRental,h,SalesAct.measure] <;> grind

def usedInstead (x : SalesAct.Use) :=
    match x with | .holdsForSaleRetentionDisplayOnly => false | _ => true

def acquiredForResale (storage : Bool) (x : UseCase) :=
    if storage then x.certificate || x.boughtForResale else x.certificate && !x.storageOnly

structure Accrual where
    taxableFromStamp : Option Nat
    measureCents : Nat
    eachPeriodIncludingOutsideCalifornia : Bool
    electionIrrevocable : Bool
    deriving Repr,ToJson,DecidableEq

def whenUsed (x : UseCase) : Accrual :=
    let z := measure x.price x.use
    ⟨some x.firstUseOrStorage.stamp,z.1,z.2,z.2⟩

def initialMeasure (storage : Bool) (x : UseCase) :=
    if !x.firstUseOrStorage.valid then none
    else if acquiredForResale storage x && usedInstead x.use then some (whenUsed x)
    else some (Accrual.mk none 0 false false)

theorem storage_and_use (storage : Bool) (x : UseCase) (v : Accrual) :
    initialMeasure storage x=some v ↔ x.firstUseOrStorage.valid ∧
      (if acquiredForResale storage x ∧ usedInstead x.use then
        v.taxableFromStamp=some x.firstUseOrStorage.stamp ∧
        v.measureCents=(measure x.price x.use).1 ∧
        v.eachPeriodIncludingOutsideCalifornia=(measure x.price x.use).2 ∧
        v.electionIrrevocable=v.eachPeriodIncludingOutsideCalifornia
       else v=⟨none,0,false,false⟩) := by
    cases v; simp [initialMeasure,whenUsed];grind

theorem cost_or_fair_value (cost actual : Nat) (loans : List Nat) (agency : Option Nat) :
    measure cost .other=(cost,false) ∧
    measure cost (.deliveryOrRepairAccommodation loans)=(loans.sum,false) ∧
    measure cost (.frequentDemoMixed actual)=(actual,false) ∧
    measure cost (.onlyMTELease false actual agency)=(cost,false) ∧
    measure cost (.onlyMTELease true actual agency)=(agency.getD actual,true) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩

def borrowed : UseCase :=
    ⟨true,true,false,.deliveryOrRepairAccommodation [34000,26000],9000000,⟨2025,7,22⟩⟩
def onRental (whenFiled : Nat) : EquipmentElection :=
    ⟨true,true,121,some whenFiled,41000,1000,none⟩
end TaxLaw.RetailTransactionsLaw
