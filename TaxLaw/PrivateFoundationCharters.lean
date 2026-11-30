import TaxLaw.LossAndRenewalOfExemption
namespace TaxLaw.EntityIncomeLaw
open Lean
structure RecognitionNotices where
   charityClassHere : Bool
   privateFoundation : Bool
   churchIntegratedAuxiliaryOrAssociation : Bool
   exceptedByRegulation : Bool
   normalAnnualGross : Nat
   formedStamp : Nat
   properlyApplied : Bool
   evaluatingPeriodBeforeLateNotice : Bool
   nonFoundationNoticeInTimeAndManner : Bool
   firstFinalStateRegulationDay : Nat
   stateDeadlineDay : Nat
   sponsoring4966 : Bool
   deriving Repr,ToJson,FromJson

def waiver (ca : Bool) (s : RecognitionNotices) :=
    s.churchIntegratedAuxiliaryOrAssociation || s.exceptedByRegulation ||
        (!s.privateFoundation && (ca || s.normalAnnualGross≤5000))

def initialStatusBar (ca : Bool) (s : RecognitionNotices) :=
    !ca && !waiver false s && s.formedStamp>19691009 &&
       (!s.properlyApplied || s.evaluatingPeriodBeforeLateNotice)

structure CharterClauses where
   requiresDistributionAvoiding4942 : Bool
   barsSelfDealing4941 : Bool
   barsExcessHoldings4943 : Bool
   barsJeopardizingInvestments4944 : Bool
   barsTaxableExpenditures4945 : Bool
   yearBeganBefore1972 : Bool
   necessaryProceedingBegunBefore1972 : Bool
   pendingAfter1971OrPostOrderInstrumentStillPreventsCompliance : Bool
   deriving Repr,ToJson,FromJson

def mandatoryTerms (ca : Bool) (s : CharterClauses) :=
    s.requiresDistributionAvoiding4942 && s.barsSelfDealing4941 &&
        s.barsExcessHoldings4943 && s.barsJeopardizingInvestments4944 &&
         (ca || s.barsTaxableExpenditures4945)

structure CharterCase where
    notices : RecognitionNotices
    instrument : CharterClauses
    trust4947 : Bool
    exemptionForPeriodEstablishedUnder501c3Or23701d : Bool
    correspondingRequirementsDeterminedMetFederally : Bool
    imposed507c : Bool
    after507aNotice : Bool
    substantialContributorDuringOrAfterActionYear : Bool
    entireUnpaidTaxAbatedUnder507g : Bool
    deriving Repr,ToJson,FromJson

def meetsInstrument (ca forGift : Bool) (x : CharterCase) :=
    let z := x.instrument
    mandatoryTerms ca z || (x.notices.formedStamp<19700101 &&
       ((ca && z.yearBeganBefore1972) ||
        (!forGift && z.necessaryProceedingBegunBefore1972 &&
          z.pendingAfter1971OrPostOrderInstrumentStillPreventsCompliance)))

def terminatedGiftBar (x : CharterCase) :=
    x.imposed507c && !x.entireUnpaidTaxAbatedUnder507g &&
       (x.after507aNotice || x.substantialContributorDuringOrAfterActionYear)

def giftDenied (ca : Bool) (x : CharterCase) :=
    terminatedGiftBar x ||
    ((x.notices.privateFoundation || x.trust4947) && !meetsInstrument ca true x) ||
    (if ca then !x.exemptionForPeriodEstablishedUnder501c3Or23701d
      else initialStatusBar false x.notices)

structure ConditionsOfCharter where
    cannotUse501c3Under508a : Bool
    presumedPrivate : Bool
    caNonFoundationNoticeDeadline : Option Nat
    termsPreventEntityExemption : Bool
    coveredGiftOrBequestBarred : Bool
    mustDiscloseIntendedOrActualDAFsAndOperation : Bool
    deriving Repr,ToJson,DecidableEq

def nonFoundationNotice (ca : Bool) (s : RecognitionNotices) :=
   s.charityClassHere && !waiver ca s && !initialStatusBar ca s

def deemedByIRS (ca : Bool) (s : CharterCase) :=
    ca && s.correspondingRequirementsDeterminedMetFederally

def noticeDeadline (s : RecognitionNotices) :=
    max s.stateDeadlineDay (s.firstFinalStateRegulationDay+90)

def checkCharter (ca : Bool) (x : CharterCase) : ConditionsOfCharter :=
    let n := x.notices
    let recheck := !deemedByIRS ca x
    let needs := recheck && nonFoundationNotice ca n
    ⟨initialStatusBar ca n,needs && !n.nonFoundationNoticeInTimeAndManner,
       if ca && needs then some (noticeDeadline n) else none,
       recheck && n.privateFoundation && !meetsInstrument ca false x,
       recheck && giftDenied ca x,!ca && n.sponsoring4966⟩

theorem charter_and_gift_separately (b : Bool) (x : CharterCase) (v : ConditionsOfCharter) :
   some (checkCharter b x)=some v ↔
    v.cannotUse501c3Under508a=initialStatusBar b x.notices ∧
    (v.presumedPrivate ↔ ¬deemedByIRS b x ∧ nonFoundationNotice b x.notices ∧
                             ¬x.notices.nonFoundationNoticeInTimeAndManner) ∧
    v.caNonFoundationNoticeDeadline=(if b ∧ ¬deemedByIRS b x ∧ nonFoundationNotice b x.notices
           then some (noticeDeadline x.notices) else none) ∧
    (v.termsPreventEntityExemption ↔ ¬deemedByIRS b x ∧ x.notices.privateFoundation ∧
       ¬meetsInstrument b false x) ∧
    (v.coveredGiftOrBequestBarred ↔ ¬deemedByIRS b x ∧ giftDenied b x) ∧
    (v.mustDiscloseIntendedOrActualDAFsAndOperation ↔ ¬b ∧ x.notices.sponsoring4966) := by
    cases v; cases h : deemedByIRS b x <;> simp [checkCharter,h] <;> grind (splits := 15)

theorem no_judicial_grace_for_gifts (b : Bool) (x : CharterCase) :
   meetsInstrument b true x ↔ mandatoryTerms b x.instrument ∨
      (b ∧ x.notices.formedStamp<19700101 ∧ x.instrument.yearBeganBefore1972) := by
   simp [meetsInstrument];grind

theorem abatement_removes_only_termination_bar (ca : Bool) (x : CharterCase)
    (h : x.entireUnpaidTaxAbatedUnder507g) :
    giftDenied ca x ↔
       ((x.notices.privateFoundation ∨ x.trust4947) ∧ ¬meetsInstrument ca true x) ∨
       (if ca then ¬x.exemptionForPeriodEstablishedUnder501c3Or23701d
         else initialStatusBar false x.notices=true) := by
    cases ca <;> simp [giftDenied,terminatedGiftBar,h]

def disputedCharter : CharterCase :=
   ⟨⟨true,true,false,false,60000,19650101,true,false,false,20,89,false⟩,
    ⟨true,false,true,true,true,false,true,true⟩,false,true,false,true,true,false,true⟩
end TaxLaw.EntityIncomeLaw
