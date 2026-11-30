import TaxLaw.CourtAndBoardReview
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (OtherEvidence FederalRequest)

-- FTB may investigate and grant an independent state claim even when
-- another filer's evidence removes the route based on a federal grant.
structure GrantEvidence where
  stateRequestReceived : Date
  sameUnderstatementFactsAndLiabilities : Bool
  actualGrant6015ByIRS : Bool
  copyFurnished : Bool
  issuesAndLiabilitiesClear : Bool
  otherFilersEvidence : OtherEvidence
  receivedObjection : Option Date
  beforeExpirationOnLastDay : Bool
  demonstratedMatchingFederalRequest : Option Date
  ftbDetermination : Option Date
  federalActionFinal : Bool
  conflictWithStateRuleOrLaw : Bool
  liabilityAroseAfter19991010OrStillUnpaidThen : Bool
  deriving Repr, ToJson, FromJson

def timelyEvidence (p : SpouseProcedure) (t : GrantEvidence) :=
   t.receivedObjection.any (fun d => d.valid && d.stamp≤p.today.stamp &&
     !p.notifiedOtherOfClaim.any (fun n =>
        let endDay := civilDay n+30
        civilDay d>endDay || (civilDay d==endDay && !t.beforeExpirationOnLastDay)))

def shownBeforeDecision (p : SpouseProcedure) (t : GrantEvidence) :=
   t.demonstratedMatchingFederalRequest.any (fun d => d.valid && d.stamp≤p.today.stamp &&
      !t.ftbDetermination.any (fun z => !z.valid || z.stamp≤d.stamp))

def federalEvidence (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence) : FederalRequest :=
  ⟨q.applicant.jointReturn,t.stateRequestReceived.valid && t.stateRequestReceived.stamp≤p.today.stamp,
   t.sameUnderstatementFactsAndLiabilities,t.actualGrant6015ByIRS,t.copyFurnished,t.issuesAndLiabilitiesClear,
   t.otherFilersEvidence,timelyEvidence p t,shownBeforeDecision p t,t.federalActionFinal,
   q.earlier.revised19006bInDissolution⟩

-- Proof of a pending federal request concerns common request facts (§j).
-- Matching a favorable *determination* and liabilities is a separate §i test.
def federalStatusInState (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence) : Returns.Link :=
  let x := federalEvidence q p t
  let r := Returns.links x
  {r with
    federalEligibilityRoute:=r.federalEligibilityRoute && !conclusiveIssue q.earlier
    mayNotDenyYet:=(Returns.links {x with sameFactsAndLiabilities:=true}).mayNotDenyYet
    mayRequestSupport:=x.stateJointReturn && x.stateRequest && x.grantedFederal6015 &&
         x.furnishedDetermination && !x.issuesAndLiabilitiesClear && !r.enumeratedObjection}

theorem matching_pending_bars_denial (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence) :
  (federalStatusInState q p t).mayNotDenyYet ↔ q.applicant.jointReturn ∧
   (federalEvidence q p t).stateRequest ∧ shownBeforeDecision p t ∧ ¬t.federalActionFinal := by
    simp [federalStatusInState,Returns.pending_holds_denial,federalEvidence,and_assoc]

theorem relief_must_be_documented (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence)
   (h : (federalStatusInState q p t).federalEligibilityRoute) :
    t.actualGrant6015ByIRS ∧ t.copyFurnished ∧ t.sameUnderstatementFactsAndLiabilities ∧
    ¬(federalStatusInState q p t).enumeratedObjection ∧ ¬q.earlier.revised19006bInDissolution := by
  simp only [federalStatusInState,Returns.links,federalEvidence,Bool.and_eq_true] at *
  grind

def stateReliefTail (q : JointDeficiency) (p : SpouseProcedure) (t : GrantEvidence) : ReliefRows :=
   let link := federalStatusInState q p t
   let x := federalEvidence q p t
   let objection := link.enumeratedObjection
   [discretionaryRemedy true q,
    [guide True False "FTB may provide other allocation methods by regulation."],
    [guide True t.conflictWithStateRuleOrLaw
       "Apply Treasury §6015 regulations here and in specifically referenced sections."],
    [guide t.liabilityAroseAfter19991010OrStillUnpaidThen False "1999 Chapter 931 §5 amendments apply."],
    [guide link.federalEligibilityRoute False "Eligible for state relief by the federal determination route."],
    [guide x.stateRequest False "Relief has been requested separately from FTB."],
    [guide x.sameFactsAndLiabilities False "Underlying facts, understatement and liabilities agree."],
    [guide x.furnishedDetermination False "Copy of the federal determination supplied.",
     guide link.mayRequestSupport False "FTB may request reasonably necessary supporting records."],
    [guide objection False "Do not apply subdivision (i). Independently consider any other available state relief."],
    [guide (objection ∧ x.otherEvidence = .differentFacts) False "Material mismatch objection."],
    [guide (objection ∧ x.otherEvidence = .noOrChangedGrant) False "Absent or changed federal determination objection."],
    [guide (objection ∧ x.otherEvidence = .noParticipationOpportunity) False
       "Other filer lacked opportunity to participate at the federal administrative or judicial stage."],
    [guide link.mayNotDenyYet False "FTB cannot deny in whole or part before federal action is final."],
    [guide link.cannotGrantUnder18533 False "Prior court revision under §19006(b) bars a grant here."],
    [guide True False "FTB rules or procedures here are outside Government Code §§11340 et seq."],
    [guide (p.today.year≥2009) False "Section operative since January 1, 2009."],
    [guide (p.today.year≥2009) False "Amendments of (i) and (j) operative since January 1, 2009."],
    [guide (t.stateRequestReceived.valid ∧ t.stateRequestReceived.year≥2011) False
       "Amendments of (e), (g) and (h) apply to this request."]]

def federalGrant (objected : Bool) : GrantEvidence :=
   ⟨⟨2027,2,18⟩,true,true,true,true,.noParticipationOpportunity,
    (if objected then some ⟨2027,8,19⟩ else none),false,some ⟨2027,8,9⟩,none,true,false,true⟩

def pendingGrant : GrantEvidence :=
   {federalGrant false with actualGrant6015ByIRS:=false,copyFurnished:=false,federalActionFinal:=false}

theorem objection_is_local :
   let q := spouseExample 11
   let a := federalStatusInState q spouseWaiting
   (a (federalGrant false)).federalEligibilityRoute=true ∧
   (a (federalGrant true)).federalEligibilityRoute=false ∧
   (spouseRemedy true q).mandatoryBPlusAttributableAmounts=100000 ∧
   (a pendingGrant).mayNotDenyYet=true := by decide +kernel
end TaxLaw.CodeConstructionLaw
