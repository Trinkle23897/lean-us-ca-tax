import TaxLaw.SellerPermitBranches
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesProvider : LocalCases.Branches (Permits.Support) (ProviderSale) where
   subject := fun x => x.approval.any validApproval && x.d.valid && x.supplement12306_6Cents≤x.considerationCashPlusKindCents
   overrideRule := fun x => !isSupply x
   elsewhere := fun _ => none
   normal := fun x => x.approval.map (fun a => ⟨(Permits.parties x).1,(Permits.parties x).2,true,Permits.receipts x,
          if Permits.active a x.d then California.ppm (Permits.receipts x) x.article1PlusConstitutionPPM else 0,Permits.collectible a x.d⟩)
   exceptional := fun x => some (⟨false,false,false,Permits.receipts x,0,false⟩)

theorem decideProvider (x : Permits.Support) :
   providerTax x = (branchesProvider).assigned x := by
   cases app : x.approval <;> cases activity : isSupply x <;> simp [LocalCases.Branches.assigned,branchesProvider,providerTax,onApproval,app,activity]

def branchesHomeCare : LocalCases.Branches (SupportAccount) (DutiesOnAccount) where
   subject := fun x => x.approval.any (fun a => accountWithin a x)
   overrideRule := fun x => !Permits.isSeller x.organizer
   elsewhere := fun _ => none
   normal := fun x => x.approval.map (fun a => ⟨true,Permits.collectible a x.atDay, if x.activelyArrangesRetail then
       Permits.numberIssued x.organizer x.application else 0,x.holdsPermitUnderArticle && !x.activelyArrangesRetail,true,true,
       x.examinerIsBoardOrAuthorizedInWriting,x.examinerIsBoardOrAuthorizedInWriting⟩)
   exceptional := fun x => some (⟨false,false,0,x.holdsPermitUnderArticle,false,x.provider6150,x.examinerIsBoardOrAuthorizedInWriting && x.provider6150,false⟩)

theorem decideHomeCare (x : SupportAccount) :
   supportDuties x = (branchesHomeCare).assigned x := by
   cases app : x.approval <;> cases seller : Permits.isSeller x.organizer <;>
     simp [LocalCases.Branches.assigned,branchesHomeCare,supportDuties,dutiesOnAccount,seller,app]

def branchesApprovalDates : LocalCases.Branches (Permits.Authorization) (ApprovalDates) where
   subject := fun x => validApproval x
   overrideRule := fun x => x.specifiedFinalAdverseDecision.isSome
   elsewhere := fun _ => none
   normal := fun x => some (⟨(California.Statute.plusDays 10 x.granted).stamp,(Procedure.months x.granted 3).stamp,none,none,none⟩)
   exceptional := fun x => some (calendarOfApproval x)

theorem decideApprovalDates (x : Permits.Authorization) :
   effectiveDates x = (branchesApprovalDates).assigned x := by
   cases halt : x.specifiedFinalAdverseDecision <;> simp [LocalCases.Branches.assigned,branchesApprovalDates,effectiveDates,calendarOfApproval,Permits.repeal,Permits.ihssEnd,halt]

def branchesQualityFund : LocalCases.Branches (Nat × Nat) (Int) where
   subject := fun _ => true
   overrideRule := fun x => x.2 > x.1
   elsewhere := fun _ => none
   normal := fun x => some (Int.ofNat (x.1-x.2))
   exceptional := fun x => some (-Int.ofNat (x.2-x.1))

theorem decideQualityFund (x : Nat × Nat) :
   some (qualityFund x) = (branchesQualityFund).assigned x := by
   simp [LocalCases.Branches.assigned,branchesQualityFund,qualityFund];split <;> simp_all <;> omega
end TaxLaw.RetailTransactionsLaw
