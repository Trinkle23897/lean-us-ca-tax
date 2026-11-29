import TaxLaw.CourtSteps
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
inductive SilentLaw where
  | board (fullNotice omitThe : Bool) | department | ftb
  deriving Repr,DecidableEq,ToJson,FromJson
def SilentLaw.authority : SilentLaw → Agency
  | .board .. => .board | .department => .department | .ftb => .franchise
def SilentLaw.afterNotice : SilentLaw → String
  | .board false _ => "" | _ => " of its action on the claim"
def SilentLaw.text (w : SilentLaw) : List String :=
  let agency := w.authority.text
  let article := match w with | .board _ true => "" | _ => "the "
  let ftb := w == .ftb
  let first := if ftb then
       "any refund claim within six months after the claim was filed, the taxpayer may, prior to mailing of notice of action on the refund claim"
    else "a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the " ++ agency ++ w.afterNotice
  let last := if ftb then
      " For substitution of the 120-day period for the six-month period contained in this section in a Title 11 case, see Section 505(a)(2) of Title 11 of the United States Code."
    else ""
  ["If the " ++ agency ++ " fails to mail notice of action on " ++ first ++
    ", consider the claim disallowed and bring an action against the " ++ agency ++
    " on the grounds set forth in the claim for " ++ article ++
    "recovery of the whole or any part of the amount claimed as an overpayment." ++ last]

def waitDate (w : SilentLaw) (x : CourtSteps) : Date :=
  if w == .ftb && x.bankruptcySubstitution505 then California.Statute.plusDays 120 x.filed
  else Procedure.months x.filed 6
def beforeNotice (w : SilentLaw) (x : CourtSteps) :=
  x.refundOrCredit && (w != .ftb || x.taxpayerSuingOnRefundClaim) && !mailed x && (waitDate w x).stamp < x.brought.stamp &&
    recoveryTerms x w.authority x.overpaymentClaimed
def AfterSilence (w : SilentLaw) (x : CourtSteps) :=
  ¬mailed x ∧ x.refundOrCredit ∧ (w = .ftb → x.taxpayerSuingOnRefundClaim) ∧
    x.brought.stamp > (waitDate w x).stamp ∧ Requested x w.authority x.overpaymentClaimed
theorem wait_or_bankruptcy (w : SilentLaw) (x : CourtSteps) :
    waitDate w x = if w = .ftb ∧ x.bankruptcySubstitution505 then California.Statute.plusDays 120 x.filed
                   else Procedure.months x.filed 6 := by simp [waitDate]
theorem may_treat_denied (w : SilentLaw) (x : CourtSteps) : beforeNotice w x ↔ AfterSilence w x := by
  simp [beforeNotice,AfterSilence,requests];grind
theorem no_second_window (a : SilentLaw) (b : NoticeLaw) (x : CourtSteps) :
    ¬(beforeNotice a x ∧ onNotice b x) := by
  rw [may_treat_denied,authority_after_notice];exact fun h => h.1.1 h.2.1

structure SilentResult where
  nominalWaitThrough : Date
  mayDeemAndSue : Bool
  deriving Repr,DecidableEq,ToJson
def silent (w : SilentLaw) (x : CourtSteps) : Option SilentResult :=
  if chronology x then some ⟨waitDate w x,beforeNotice w x⟩ else none
def SilentClaim (w : SilentLaw) (x : CourtSteps) (y : SilentResult) :=
  chronology x ∧ y.nominalWaitThrough = waitDate w x ∧ (y.mayDeemAndSue ↔ AfterSilence w x)
theorem silence_terms (w : SilentLaw) (x : CourtSteps) (y : SilentResult) :
    silent w x = some y ↔ SilentClaim w x y := by
  unfold SilentClaim; rw [←may_treat_denied]
  cases y; simp only [silent];split <;> grind
def silentReading (w : SilentLaw) : Reading CourtSteps SilentResult :=
  ⟨w.text,silent w,SilentClaim w,silence_terms w⟩
end TaxLaw.LiteralLaw
