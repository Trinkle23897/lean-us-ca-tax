import TaxLaw.FranchiseDefaults
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open CompanyLife (Status Notice timelyNotice reachable since)

structure SuspensionReview where
   actor : BusinessForm
   cause : DueItem
   violationContinues : Bool
   mailed : Option Notice
   reviewDay : Date
   afterSix : Bool
   transmittedToday : Bool
   deriving Repr,ToJson,FromJson

def mature (x : SuspensionReview) : DefaultClock → Bool
   | .noCause => false
   | .nonmonetary => true
   | .nonpaymentAtSix d => d.stamp<x.reviewDay.stamp || (d==x.reviewDay && x.afterSix)

def noticeTime (x : SuspensionReview) :=
   x.mailed.any (fun n => timelyNotice n && n.dateCertain.stamp≤x.reviewDay.stamp)

def authorizedNow (x : SuspensionReview) : Prop :=
   (classAndReach x.actor).2.2 ∧ x.violationContinues ∧ mature x (timeOfDefault x.cause) ∧
   ∃ n, x.mailed=some n ∧ Home.ordinal n.correctPreliminaryNoticeMailed+60≤Home.ordinal n.dateCertain ∧
        n.dateCertain.stamp≤x.reviewDay.stamp

def legalPacket (x : SuspensionReview) :=
    x.reviewDay.valid && datedDefault x.cause && x.mailed.all (fun n =>
       n.correctPreliminaryNoticeMailed.valid && n.dateCertain.valid)

/-- Action as of this day. An ineffective transmission needs
    independent resolution if the Secretary's records disagree. -/
def suspensionAction (x : SuspensionReview) : Option (Bool × Status) :=
  if !legalPacket x then none else
  let ready := reachable (businessForm x.actor) && x.violationContinues &&
    mature x (timeOfDefault x.cause) && noticeTime x
  some (ready,if !x.transmittedToday then .noAction else if !ready then .undetermined
        else if x.actor.domestic then .suspended x.reviewDay else .forfeited x.reviewDay)

theorem notice_and_transmission (x : SuspensionReview) (v : Bool × Status) :
   suspensionAction x=some v ↔ legalPacket x ∧ (v.1 ↔ authorizedNow x) ∧
   ((¬x.transmittedToday ∧ v.2=.noAction) ∨
    (x.transmittedToday ∧ ¬v.1 ∧ v.2=.undetermined) ∨
    (x.transmittedToday ∧ v.1 ∧ v.2=
       if x.actor.domestic then .suspended x.reviewDay else .forfeited x.reviewDay)) := by
   have notice : noticeTime x ↔ ∃ n,x.mailed=some n ∧
      Home.ordinal n.correctPreliminaryNoticeMailed+60≤Home.ordinal n.dateCertain ∧
      n.dateCertain.stamp≤x.reviewDay.stamp := by
       cases h : x.mailed <;> simp [noticeTime,h,timelyNotice]
   cases v with
   | mk eligible status =>
     simp [suspensionAction]
     rw [Bool.eq_iff_iff (b:=eligible)]
     simp [authorizedNow,classAndReach,←notice,and_assoc];grind

inductive CorporateAct where
  | fileExemption | perfectApplication | changeName | sellTransferExchangeCARealty
  | courtDissolves | clerkOrStateFilesDissolutionOrShortening | surrenderForeignIntrastate | other
  deriving Repr,DecidableEq,ToJson,FromJson

structure DuringDefault where
   suspendedOrForfeited : Bool
   reason23301or23301_5 : Bool
   corporationNonpaymentPart11or10_2 : Bool
   action : CorporateAct
   businessOrIncomeDuring : Bool
   secretaryCertificate : Bool
   deriving Repr,ToJson,FromJson

structure Restrictions where
   preservedPower : Bool
   realtyBar : Bool
   dissolutionBar : Bool
   taxableByThisRule : Bool
   primaFacieCertificate : Bool
   deriving Repr,DecidableEq,ToJson

def statusEffects (x : DuringDefault) : Restrictions :=
    let a := x.suspendedOrForfeited
    let saved := [CorporateAct.fileExemption,.perfectApplication,.changeName]
    let ends := [CorporateAct.courtDissolves,.clerkOrStateFilesDissolutionOrShortening,.surrenderForeignIntrastate]
    ⟨a && x.reason23301or23301_5 && saved.contains x.action,
     a && x.action==.sellTransferExchangeCARealty,
     a && x.corporationNonpaymentPart11or10_2 && ends.contains x.action,
     a && x.businessOrIncomeDuring,x.secretaryCertificate⟩

theorem powers_and_continuing_tax (x : DuringDefault) (v : Restrictions) :
   some (statusEffects x)=some v ↔
    (v.preservedPower ↔ x.suspendedOrForfeited ∧ x.reason23301or23301_5 ∧
      (x.action=.fileExemption ∨ x.action=.perfectApplication ∨ x.action=.changeName)) ∧
    (v.realtyBar ↔ x.suspendedOrForfeited ∧ x.action=.sellTransferExchangeCARealty) ∧
    (v.dissolutionBar ↔ x.suspendedOrForfeited ∧ x.corporationNonpaymentPart11or10_2 ∧
        (x.action=.courtDissolves ∨ x.action=.clerkOrStateFilesDissolutionOrShortening ∨
          x.action=.surrenderForeignIntrastate)) ∧
    (v.taxableByThisRule ↔ x.suspendedOrForfeited ∧ x.businessOrIncomeDuring) ∧
    v.primaFacieCertificate=x.secretaryCertificate := by
   rcases v with ⟨a,b,c,d,e⟩
   simp only [statusEffects,Option.some.injEq,Restrictions.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c),Bool.eq_iff_iff (b:=d)]
   simp [and_assoc];grind

def referral (postCutoff : Bool) : SuspensionReview :=
   ⟨⟨true,false,false,true,false,true⟩,debtExample 15,true,
    some ⟨⟨2025,11,1⟩,⟨2025,12,31⟩⟩,⟨2025,12,31⟩,postCutoff,true⟩
end TaxLaw.CompanyGroupLaw
