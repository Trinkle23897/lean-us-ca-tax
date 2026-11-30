import TaxLaw.ConditionalSupportServices
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits (Authorization isSeller active collectible numberIssued)
structure SupportAccount where
   atDay : California.Date
   approval : Option Authorization
   organizer : Permits.Organizer
   provider6150 : Bool
   activelyArrangesRetail : Bool
   holdsPermitUnderArticle : Bool
   application : Permits.Application
   examinerIsBoardOrAuthorizedInWriting : Bool
   deriving Repr,ToJson,FromJson

def accountWithin (a : Authorization) (p : SupportAccount) :=
    validApproval a && p.atDay.valid && active a p.atDay && a.granted.stamp≤p.atDay.stamp

structure DutiesOnAccount where
    registersAsSellerAndStatesWillActivelyArrange : Bool
    mustCollectProviderTaxReportAndPay : Bool
    permitsIssued : Nat
    immediateSurrenderAndMayRevoke : Bool
    retailerFor6486 : Bool
    keepsRequiredRecordsInvoicesReceiptsAndPapers : Bool
    examinationOfBooksAndEquipmentPermitted : Bool
    investigationOfBusinessPermitted : Bool
    deriving Repr,ToJson,DecidableEq

def dutiesOnAccount (p : SupportAccount) (a : Authorization) : DutiesOnAccount :=
    let seller := isSeller p.organizer
    let keeps := p.provider6150 || seller
    let take := seller && p.activelyArrangesRetail
    ⟨seller,seller && collectible a p.atDay,if take then numberIssued p.organizer p.application else 0,
      p.holdsPermitUnderArticle && !take,seller,keeps,
      p.examinerIsBoardOrAuthorizedInWriting && keeps,p.examinerIsBoardOrAuthorizedInWriting && seller⟩

def supportDuties (p : SupportAccount) : Option DutiesOnAccount := do
    let a ← p.approval
    if accountWithin a p then some (dutiesOnAccount p a) else none

theorem duty_only_if_in_effect (x : SupportAccount) (v : DutiesOnAccount) :
    supportDuties x=some v ↔ ∃ a,x.approval=some a ∧ accountWithin a x ∧ v=dutiesOnAccount x a := by
    cases h : x.approval <;> simp [supportDuties,h] <;> grind

theorem department_single_license (x : SupportAccount) (v : DutiesOnAccount)
    (h : supportDuties x=some v) (d : x.organizer = .stateDSS) :
    v.permitsIssued≤1 ∧ v.registersAsSellerAndStatesWillActivelyArrange ∧
    v.retailerFor6486 ∧ v.keepsRequiredRecordsInvoicesReceiptsAndPapers := by
    obtain ⟨a,_,_,rfl⟩ := (duty_only_if_in_effect x v).mp h
    have m := Permits.one_permit x.application
    simp [dutiesOnAccount,d,isSeller];split <;> grind

theorem scope_of_inspection (x : SupportAccount) (a : Authorization) :
    let d := dutiesOnAccount x a
    (d.immediateSurrenderAndMayRevoke ↔ x.holdsPermitUnderArticle ∧
      (¬isSeller x.organizer ∨ ¬x.activelyArrangesRetail)) ∧
    (d.examinationOfBooksAndEquipmentPermitted ↔ x.examinerIsBoardOrAuthorizedInWriting ∧
       (x.provider6150 ∨ isSeller x.organizer)) ∧
    (d.investigationOfBusinessPermitted ↔ x.examinerIsBoardOrAuthorizedInWriting ∧ isSeller x.organizer) ∧
    (d.mustCollectProviderTaxReportAndPay → a.received.stamp≤x.atDay.stamp) := by
   simp [dutiesOnAccount,collectible];grind

/-- Net tax receipts (signed) are credited and continuously
    appropriated to DSS under W&I §12306.6. -/
def qualityFund (x : Nat × Nat) : Int := x.1-(x.2 : Int)

theorem continuous_appropriation (x : Nat × Nat) (net : Int) :
    some (qualityFund x)=some net ↔ net+(x.2 : Int)=(x.1 : Int) := by simp [qualityFund];omega

def departmentVendor (dss : Bool) : SupportAccount :=
    ⟨⟨2025,5,19⟩,some hypotheticalApproval,if dss then .stateDSS else .publicOrNonprofitCounty,
      false,true,false,(twoLocations true).application,true⟩
end TaxLaw.RetailTransactionsLaw
