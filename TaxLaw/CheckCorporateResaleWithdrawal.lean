import TaxLaw.CheckCorporateResaleEvidence

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open RetailTransactionsLaw (EquipmentElection)
open California (Date)

structure EquipmentPeriod where
  firstLeaseReturnDue : Date
  laterCaliforniaEntryReturnDue : Option Date
  exerciseDate : Option Date
  reportedFairValueOnProperReturnOrPrescribedMethod : Bool
  leaseRequiresCents : Nat
  includesLesseeUseTaxReimbursementCents : Nat
  replacementIfBoardFindsNominal : Option Nat
  deriving Repr, ToJson, FromJson

def equipmentRecord (r : EquipmentPeriod) : EquipmentElection :=
  ⟨true,r.reportedFairValueOnProperReturnOrPrescribedMethod,
    max r.firstLeaseReturnDue.stamp ((r.laterCaliforniaEntryReturnDue.map Date.stamp).getD 0),
    r.exerciseDate.map Date.stamp,r.leaseRequiresCents,r.includesLesseeUseTaxReimbursementCents,
    r.replacementIfBoardFindsNominal⟩

def validEquipment (r : EquipmentPeriod) :=
  r.firstLeaseReturnDue.valid && r.laterCaliforniaEntryReturnDue.all Date.valid &&
    r.exerciseDate.all Date.valid && r.includesLesseeUseTaxReimbursementCents ≤ r.leaseRequiresCents

def RentalOption (r : EquipmentPeriod) :=
  r.reportedFairValueOnProperReturnOrPrescribedMethod ∧
    ∃ d, r.exerciseDate = some d ∧
      (d.stamp ≤ r.firstLeaseReturnDue.stamp ∨
       ∃ e, r.laterCaliforniaEntryReturnDue = some e ∧ d.stamp ≤ e.stamp)

theorem later_entry_deadline (r : EquipmentPeriod) :
    RetailTransactionsLaw.electRental (equipmentRecord r) ↔ RentalOption r := by
  cases a : r.exerciseDate <;> cases b : r.laterCaliforniaEntryReturnDue <;>
    simp [RetailTransactionsLaw.electRental,equipmentRecord,RentalOption,a,b] <;> grind

inductive UsePattern where
  | retentionDemoOrDisplayOnlyForOrdinaryResale
  | onlyLoansPendingDeliveryPurchaseLeaseOrRepair (valuesForEachLoanCents : List Nat)
  | frequentDemoOrDisplayForOrdinaryResaleWithOtherUse (valueForOtherPeriodsCents : Nat)
  | soleLeaseOfMobileEquipment6023 (details : EquipmentPeriod)
  | other
  deriving Repr, ToJson, FromJson

def pattern : UsePattern → SalesAct.Use
  | .retentionDemoOrDisplayOnlyForOrdinaryResale => .holdsForSaleRetentionDisplayOnly
  | .onlyLoansPendingDeliveryPurchaseLeaseOrRepair amounts => .deliveryOrRepairAccommodation amounts
  | .frequentDemoOrDisplayForOrdinaryResaleWithOtherUse amount => .frequentDemoMixed amount
  | .soleLeaseOfMobileEquipment6023 r =>
     .onlyMTELease (RetailTransactionsLaw.electRental (equipmentRecord r))
       (r.leaseRequiresCents-r.includesLesseeUseTaxReimbursementCents) r.replacementIfBoardFindsNominal
  | .other => .other

structure WithdrawalFacts where
  gaveResaleCertificate : Bool
  acquiredForResale : Bool
  storageOnly : Bool
  firstRelevantUseOrStorage : Date
  purchasePriceCents : Nat
  uses : UsePattern
  deriving Repr, ToJson, FromJson

def withdrawalRecord (q : WithdrawalFacts) : SalesAct.UseCase :=
  ⟨q.gaveResaleCertificate,q.acquiredForResale,q.storageOnly,pattern q.uses,
    q.purchasePriceCents,q.firstRelevantUseOrStorage⟩

def enoughRental (s : UsePattern) :=
  match s with | .soleLeaseOfMobileEquipment6023 r => validEquipment r | _ => true

def withdrawnStock (useArticle : Bool) (x : WithdrawalFacts) :=
  if enoughRental x.uses then RetailTransactionsLaw.initialMeasure useArticle (withdrawalRecord x) else none

def TriggersUse (useArticle : Bool) (q : WithdrawalFacts) :=
  (q.gaveResaleCertificate ∧ (useArticle ∨ ¬q.storageOnly) ∨ useArticle ∧ q.acquiredForResale) ∧
    q.uses ≠ .retentionDemoOrDisplayOnlyForOrdinaryResale

def FairValue (r : EquipmentPeriod) (n : Nat) :=
   r.replacementIfBoardFindsNominal = some n ∨
   (r.replacementIfBoardFindsNominal = none ∧
       n + r.includesLesseeUseTaxReimbursementCents = r.leaseRequiresCents)

def BasisOfUse (x : WithdrawalFacts) (n : Nat) (recurring : Bool) :=
  match x.uses with
  | .onlyLoansPendingDeliveryPurchaseLeaseOrRepair values => n = values.sum ∧ ¬recurring
  | .frequentDemoOrDisplayForOrdinaryResaleWithOtherUse value => n = value ∧ ¬recurring
  | .soleLeaseOfMobileEquipment6023 r =>
     (RentalOption r ∧ recurring ∧ FairValue r n) ∨
     (¬RentalOption r ∧ ¬recurring ∧ n = x.purchasePriceCents)
  | .other => n = x.purchasePriceCents ∧ ¬recurring
  | .retentionDemoOrDisplayOnlyForOrdinaryResale => n = 0 ∧ ¬recurring

theorem per_loan_or_period (x : WithdrawalFacts) (n : Nat) (b : Bool) (h : enoughRental x.uses) :
    SalesAct.measure x.purchasePriceCents (pattern x.uses) = (n,b) ↔ BasisOfUse x n b := by
  cases k : x.uses <;> simp [pattern,SalesAct.measure,BasisOfUse,k] <;> try grind
  case soleLeaseOfMobileEquipment6023 r =>
    have bound := h
    simp [enoughRental,k,validEquipment] at bound
    simp only [←later_entry_deadline,FairValue]
    cases RetailTransactionsLaw.electRental (equipmentRecord r) <;>
      cases r.replacementIfBoardFindsNominal <;> simp <;> grind

def Accrued (a : Bool) (x : WithdrawalFacts) (v : RetailTransactionsLaw.Accrual) :=
  enoughRental x.uses ∧ x.firstRelevantUseOrStorage.valid ∧
    ((TriggersUse a x ∧ v.taxableFromStamp = some x.firstRelevantUseOrStorage.stamp ∧
      BasisOfUse x v.measureCents v.electionIrrevocable ∧
      v.eachPeriodIncludingOutsideCalifornia = v.electionIrrevocable) ∨
     (¬TriggersUse a x ∧ v = ⟨none,0,false,false⟩))

theorem first_nonresale_act (a : Bool) (x : WithdrawalFacts) (v : RetailTransactionsLaw.Accrual) :
    withdrawnStock a x = some v ↔ Accrued a x v := by
  have duty : RetailTransactionsLaw.acquiredForResale a (withdrawalRecord x) ∧
     RetailTransactionsLaw.usedInstead (pattern x.uses) ↔ TriggersUse a x := by
    cases a <;> cases k : x.uses <;> simp [TriggersUse,withdrawalRecord,pattern,k,
       RetailTransactionsLaw.acquiredForResale,RetailTransactionsLaw.usedInstead]
  by_cases h : enoughRental x.uses
  · have basis := per_loan_or_period x v.measureCents v.electionIrrevocable h
    simp only [withdrawnStock,h,ite_true,RetailTransactionsLaw.storage_and_use,Accrued,←duty,←basis]
    simp [withdrawalRecord,Prod.ext_iff]
    grind
  · simp [withdrawnStock,Accrued,h]

def equipmentForRent : EquipmentPeriod :=
  ⟨⟨2025,4,30⟩,some ⟨2025,7,31⟩,some ⟨2025,7,31⟩,true,107250,7250,none⟩
def leasingEquipment : WithdrawalFacts :=
  ⟨true,true,false,⟨2025,5,1⟩,2400000,.soleLeaseOfMobileEquipment6023 equipmentForRent⟩
def resaleUse (storage : Bool) := established "Accrual date or election-period rental and reimbursement figures"
  (first_nonresale_act storage) leasingEquipment
def usedAfterCertificate := resaleUse false
def storedAfterPurchase := resaleUse true

theorem election_deadline_inclusive :
    withdrawnStock false leasingEquipment = some ⟨some 20250501,100000,true,true⟩ ∧
    withdrawnStock true {leasingEquipment with
       uses := .soleLeaseOfMobileEquipment6023 {equipmentForRent with exerciseDate := some ⟨2025,8,1⟩}} = some ⟨some 20250501,2400000,false,false⟩ := by
   decide +kernel

end TaxLaw.CheckCorporate
