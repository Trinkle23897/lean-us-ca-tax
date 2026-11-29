import TaxLaw.NoticeVenues
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
open California.Statute (plusDays)
structure CourtSteps where
  refundOrCredit : Bool
  taxpayerSuingOnRefundClaim : Bool
  claimantBrings : Bool
  defendantOrStatutorySuccessor : Agency
  claimRoutes : List ClaimRoute
  motorArticle2 : Bool
  court : District
  filed : Date
  brought : Date
  agencyNoticeMailed : Option Date
  sameDayMailBeforeAction : Option Bool
  claimGrounds : List Nat
  suitGrounds : List Nat
  overpaymentClaimed : Nat
  disallowed : Nat
  recoverySought : Nat
  noPriorTimelyAction : Bool
  bankruptcySubstitution505 : Bool
  deriving Repr,ToJson,FromJson
def chronology (x : CourtSteps) :=
  x.filed.valid && x.brought.valid && x.filed.stamp ≤ x.brought.stamp &&
    x.agencyNoticeMailed.all (fun d => d.valid && d.stamp ≥ x.filed.stamp &&
      (x.brought != d || x.sameDayMailBeforeAction.isSome)) &&
    x.disallowed ≤ x.overpaymentClaimed
def mailed (x : CourtSteps) := x.agencyNoticeMailed.any (fun d =>
  d.stamp < x.brought.stamp || (x.brought == d && x.sameDayMailBeforeAction == some true))
def subsetGrounds (x : CourtSteps) :=
  !x.suitGrounds.isEmpty && x.suitGrounds.all x.claimGrounds.contains
def recoveryTerms (x : CourtSteps) (authority : Agency) (limit : Nat) :=
  x.claimantBrings && x.defendantOrStatutorySuccessor == authority &&
    subsetGrounds x && 0 < x.recoverySought && x.recoverySought ≤ limit
def Requested (x : CourtSteps) (authority : Agency) (limit : Nat) :=
  x.claimantBrings ∧ x.defendantOrStatutorySuccessor = authority ∧
  x.suitGrounds ≠ [] ∧ (∀ i ∈ x.suitGrounds, i ∈ x.claimGrounds) ∧
  0 < x.recoverySought ∧ x.recoverySought ≤ limit
theorem requests (x : CourtSteps) (authority : Agency) (limit : Nat) :
    recoveryTerms x authority limit ↔ Requested x authority limit := by
  simp [recoveryTerms,subsetGrounds,Requested,and_assoc]
theorem same_date_uncertain (x : CourtSteps) (same : x.agencyNoticeMailed = some x.brought)
    (gap : x.sameDayMailBeforeAction = none) : ¬chronology x := by simp [chronology,same,gap]
theorem same_date_known (x : CourtSteps) (same : x.agencyNoticeMailed = some x.brought) :
    mailed x ↔ x.sameDayMailBeforeAction = some true := by simp [mailed,same]

def preferred (w : NoticeLaw) (x : CourtSteps) :=
  x.refundOrCredit && (w.route == .general || x.claimRoutes.contains w.route) && mailed x
def ninetyAfter (x : CourtSteps) := plusDays 90 (x.agencyNoticeMailed.getD x.filed)
abbrev timelyAfter (x : CourtSteps) := x.brought.stamp ≤ (ninetyAfter x).stamp
def onNotice (w : NoticeLaw) (x : CourtSteps) :=
  preferred w x && decide (timelyAfter x) && x.court.competentCaliforniaCourt &&
    x.court.inForum w.venue && recoveryTerms x (w.target x.motorArticle2) x.disallowed
def InTimeOnNotice (w : NoticeLaw) (x : CourtSteps) :=
  mailed x ∧ x.refundOrCredit ∧ (w.route = .general ∨ w.route ∈ x.claimRoutes) ∧
    x.brought.stamp ≤ (ninetyAfter x).stamp ∧ x.court.competentCaliforniaCourt ∧
    x.court.inForum w.venue ∧ Requested x (w.target x.motorArticle2) x.disallowed
theorem authority_after_notice (w : NoticeLaw) (q : CourtSteps) :
    onNotice w q ↔ InTimeOnNotice w q := by
  simp [onNotice,preferred,timelyAfter,InTimeOnNotice,requests];grind
end TaxLaw.LiteralLaw
