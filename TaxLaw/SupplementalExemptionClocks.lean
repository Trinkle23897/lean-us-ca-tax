import TaxLaw.SupplementExempt
import TaxLaw.ArtMadeByMembers
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open California.Statute (plusDays)
open Supp (Claim SupplementalClaim TypeOfClaim Relief)
open SaleExemptionsLaw (Organization cThree)

-- One positive supplemental assessment. Other conditions of exemption
-- are externally determined; the extension depends on federal status.
structure ClaimRecord where
  qualifyingEvent : Date
  allLocalQualificationsMet : Option Date
  federalOrganization : Option Organization
  category : TypeOfClaim
  assessmentNotice : Date
  firstInstallmentDelinquent : Date
  completeClaimOrAmendment : Option Date
  noFilingRequired : Bool
  grantedHouseholdClaimStillCurrent : Bool
  constructionOnExemptRoll : Bool
  otherListedExemptPropertyAndSameUse : Bool
  exemptionAmount : Nat
  alreadyExemptThisRoll : Nat
  increaseDollars : Nat
  taxPenaltyInterestEligibleCents : Nat
  deriving Repr, ToJson, FromJson

def actualClaim (x : ClaimRecord) : SupplementalClaim :=
  let q : Claim :=
    ⟨x.category,x.federalOrganization.any cThree,
     x.allLocalQualificationsMet.map (fun d => civilDay d-civilDay x.qualifyingEvent),
     !x.noFilingRequired,x.grantedHouseholdClaimStillCurrent,x.constructionOnExemptRoll,
     x.otherListedExemptPropertyAndSameUse,
     x.completeClaimOrAmendment.map (fun d => civilDay d-civilDay x.assessmentNotice),
     civilDay x.firstInstallmentDelinquent-civilDay x.assessmentNotice,x.exemptionAmount⟩
  ⟨q,x.alreadyExemptThisRoll,x.increaseDollars,x.taxPenaltyInterestEligibleCents⟩

def daysToMeetUse (q : ClaimRecord) := Supp.capDays (actualClaim q).applicant

theorem needs_federal_status (q : ClaimRecord) :
    daysToMeetUse q = 180 ↔ ∃ g, q.federalOrganization=some g ∧
        TaxExempt.code g.federal=3 ∧ EntityIncomeLaw.categoryFact false g.federal ∧
        g.otherStatusConditionsMet := by
  cases h : q.federalOrganization <;>
    simp [daysToMeetUse,Supp.capDays,actualClaim,h,← SaleExemptionsLaw.federal_dependency]

structure ExemptionClocks where
  useBy : Date
  fullClaimByIfRequired : Date
  filingAlreadyCovered : Bool
  relief : Relief
  deriving Repr, ToJson, DecidableEq

def resultForClaim (x : ClaimRecord) : ExemptionClocks :=
  let q := actualClaim x
  ⟨plusDays (daysToMeetUse x) x.qualifyingEvent,plusDays 30 x.assessmentNotice,
   Supp.carryClaim q.applicant,Supp.claim q⟩

inductive ExemptionDecision where
  | qualifyingLimit (days : Nat) (met : Bool)
  | previousDollars (stillAllowed : Nat)
  | applyToIncrease (clocks : ExemptionClocks)
  | ordinaryLimitInstead
  deriving Repr, ToJson, DecidableEq

def newExemption (k : String) (x : ClaimRecord) : Option (Resolution ExemptionDecision) := do
  guard (x.qualifyingEvent.valid2025 && x.assessmentNotice.valid && x.firstInstallmentDelinquent.valid)
  guard (x.qualifyingEvent.stamp≤x.assessmentNotice.stamp &&
          x.assessmentNotice.stamp<x.firstInstallmentDelinquent.stamp &&
          x.allLocalQualificationsMet.all Date.valid && x.completeClaimOrAmendment.all Date.valid)
  guard (!(Supp.household x.category && x.federalOrganization.isSome))
  let q := actualClaim x
  let longer := q.applicant.qualifies501c3
  let eligible := Supp.eligible q.applicant
  match k with
  | "75.22" => return ⟨true,longer,.ordinaryLimitInstead,.qualifyingLimit 90 eligible,
                              .qualifyingLimit 180 eligible⟩
  | "75.24" => return .onlyWhen longer .ordinaryLimitInstead (.qualifyingLimit 180 eligible)
  | "75.20" => return .onlyWhen true .ordinaryLimitInstead (.previousDollars (Supp.claim q).previousPreserved)
  | "75.21" => return .onlyWhen true .ordinaryLimitInstead (.applyToIncrease (resultForClaim x))
  | _ => none

theorem old_exemption_preserved (x : ClaimRecord) :
    (resultForClaim x).relief.previousPreserved = x.alreadyExemptThisRoll :=
    Supp.preserve_previous (actualClaim x)

def lateMember (campaign : Bool) (qualifyAt : Nat) : ClaimRecord :=
  let event := Date.mk 2025 1 10
  ⟨event,some (plusDays qualifyAt event),some (SaleExemptionsLaw.artsCenter campaign).seller,
   .welfareOrEnumerated,⟨2025,7,29⟩,⟨2025,12,10⟩,some ⟨2025,9,2⟩,
   false,false,false,false,600000,100000,500000,500000⟩

def afterCampaign (intervened : Bool) (days : Nat) :=
   let x := lateMember intervened days
   let r := resultForClaim x
   (r.relief.eligible,r.relief.cancelOrRefundCents,r.relief.previousPreserved)

set_option maxRecDepth 30000 in
theorem day_180_depends_on_category :
   afterCampaign false 180 = (true,475000,100000) ∧
   afterCampaign false 181 = (false,0,100000) ∧
   afterCampaign true 180 = (false,0,100000) := by decide +kernel

theorem supplemental_claim (k : String) (x : ClaimRecord) (v : ExemptionDecision) :
    resolve (newExemption k) x=some v ↔ permits (newExemption k) x v :=
  prescribed_effect (newExemption k) x v
end TaxLaw.RealEstateLaw
