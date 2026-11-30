import TaxLaw.SpecialPermitRequirements
import TaxLaw.SupportServices
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits (Authorization Support parties receipts collectible active ihssEnd)
deriving instance Repr,ToJson,FromJson for Permits.Services,Permits.Organizer,Authorization,Support

/-- This is a conditional rule, not a finding that federal approval
    ever occurred. A missing approval produces a request for review.
    A supply classifies the seller under §6150(h); the proposed rate
    excludes rates outside §6151(b). -/
def isSupply (s : Support) :=
    s.recipientNaturalInCA && s.service != .other && ((parties s).1 || (parties s).2)
def validApproval (a : Authorization) :=
    a.granted.valid && a.received.valid && a.implementation.valid &&
     a.granted.stamp≤a.received.stamp && a.specifiedFinalAdverseDecision.all (·.valid)

structure ProviderSale where
    providerIsArranger : Bool
    providerIsNaturalPerson : Bool
    includedSupport : Bool
    grossReceiptsCents : Nat
    taxCentsIfApproved : Nat
    mayCollect : Bool
    deriving Repr,ToJson,DecidableEq

def onApproval (s : Support) (a : Authorization) : ProviderSale :=
   let taxable := active a s.d && isSupply s
   ⟨(parties s).1 && isSupply s,(parties s).2 && isSupply s,isSupply s,receipts s,
    if taxable then California.ppm (receipts s) s.article1PlusConstitutionPPM else 0,
    collectible a s.d && isSupply s⟩

def providerTax (x : Support) : Option ProviderSale := do
    let a ← x.approval
    if validApproval a && x.d.valid && x.supplement12306_6Cents≤x.considerationCashPlusKindCents then
        some (onApproval x a) else none

theorem support_service_sale (s : Support) (r : ProviderSale) :
   providerTax s=some r ↔ s.d.valid ∧ s.supplement12306_6Cents≤s.considerationCashPlusKindCents ∧
     ∃ a,s.approval=some a ∧ validApproval a ∧ r=onApproval s a := by
   cases a : s.approval <;> simp [providerTax,a] <;> grind

theorem provider_and_amount (q : Support) (a : Authorization)
     (supplement : q.supplement12306_6Cents≤q.considerationCashPlusKindCents) :
   let v := onApproval q a
   (v.providerIsArranger → ¬v.providerIsNaturalPerson) ∧
   v.grossReceiptsCents+q.supplement12306_6Cents=q.considerationCashPlusKindCents ∧
   (v.mayCollect → a.received.stamp≤q.d.stamp ∧ 20120101≤q.d.stamp ∧
      v.taxCentsIfApproved=California.ppm v.grossReceiptsCents q.article1PlusConstitutionPPM) := by
   simp [onApproval,parties,receipts,collectible,active];grind

structure ApprovalDates where
   tellBoardAndLegislativeCommitteesBy : Nat
   prepaymentRulesApplyNoLaterThan : Nat
   notifyBoardOfAdverseDecisionBy : Option Nat
   inoperative : Option Nat
   repealed : Option Nat
   deriving Repr,ToJson,DecidableEq

def calendarOfApproval (a : Authorization) : ApprovalDates :=
   ⟨(California.Statute.plusDays 10 a.granted).stamp,(Procedure.months a.granted 3).stamp,
    a.specifiedFinalAdverseDecision.map (fun d => (California.Statute.plusDays 10 d).stamp),
    (ihssEnd a).map California.Date.stamp,(Permits.repeal a).map California.Date.stamp⟩

def effectiveDates (a : Authorization) :=
    if validApproval a then some (calendarOfApproval a) else none

theorem approval_and_inoperative_date (a : Authorization) (v : ApprovalDates) :
    effectiveDates a=some v ↔ validApproval a ∧
      v.tellBoardAndLegislativeCommitteesBy=(California.Statute.plusDays 10 a.granted).stamp ∧
      v.prepaymentRulesApplyNoLaterThan=(Procedure.months a.granted 3).stamp ∧
      v.notifyBoardOfAdverseDecisionBy=a.specifiedFinalAdverseDecision.map
                                      (fun d => (California.Statute.plusDays 10 d).stamp) ∧
      v.inoperative=a.specifiedFinalAdverseDecision.map
                    (fun d => (SalesAct.nextQuarter (California.Statute.plusDays 30 d)).stamp) ∧
      v.repealed=(ihssEnd a).map (fun d => ((⟨d.year+1,1,1⟩:California.Date).stamp)) := by
    cases v
    simp [effectiveDates,calendarOfApproval,ihssEnd,Permits.repeal,Function.comp_def];grind

def hypotheticalApproval : Authorization :=
    ⟨⟨2025,3,8⟩,⟨2025,2,1⟩,⟨2025,3,9⟩,some ⟨2025,6,5⟩⟩
def hypotheticalCare (received : Bool) : Support :=
    ⟨some hypotheticalApproval,⟨2025,3,if received then 9 else 8⟩,.nongovernment,true,true,true,
      .personalCareListed,110000,10000,60000⟩
end TaxLaw.RetailTransactionsLaw
