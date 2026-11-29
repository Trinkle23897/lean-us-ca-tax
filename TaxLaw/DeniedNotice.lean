import TaxLaw.WaitingToSue
namespace TaxLaw.LiteralLaw
open Lean
structure NoticeResult where
  lastNominalDay : Option California.Date
  maySueOnTheseTerms : Bool
  expressWaiver : Bool
  attorneyGeneralMustDefendAuthorizedAction : Bool
  deriving Repr,DecidableEq,ToJson
def missed (w : NoticeLaw) (x : CourtSteps) :=
  w.waives && preferred w x && x.disallowed > 0 && x.noPriorTimelyAction && !decide (timelyAfter x)
def afterMail (w : NoticeLaw) (x : CourtSteps) : Option NoticeResult :=
  if chronology x then
    some ⟨if preferred w x then some (ninetyAfter x) else none,
          onNotice w x,missed w x,w == .countyState && onNotice w x⟩
  else none
def NoticeBasis (w : NoticeLaw) (x : CourtSteps) (y : NoticeResult) :=
  chronology x ∧
    y.lastNominalDay = (if preferred w x then some (ninetyAfter x) else none) ∧
    (y.maySueOnTheseTerms ↔ InTimeOnNotice w x) ∧
    (y.expressWaiver ↔ w.waives ∧ preferred w x ∧ 0 < x.disallowed ∧
       x.noPriorTimelyAction ∧ (ninetyAfter x).stamp < x.brought.stamp) ∧
    (y.attorneyGeneralMustDefendAuthorizedAction ↔ w = .countyState ∧ InTimeOnNotice w x)
theorem after_terms (w : NoticeLaw) (x : CourtSteps) (y : NoticeResult) :
    afterMail w x = some y ↔ NoticeBasis w x y := by
  have rule : missed w x ↔ w.waives ∧ preferred w x ∧ 0 < x.disallowed ∧
       x.noPriorTimelyAction ∧ (ninetyAfter x).stamp < x.brought.stamp := by
    simp [missed,timelyAfter,and_assoc]
  have ag : ((w == .countyState) && onNotice w x) ↔ w = .countyState ∧ onNotice w x := by simp
  unfold NoticeBasis; rw [←authority_after_notice,←rule,←ag];cases y
  simp only [afterMail];split <;> grind
theorem no_waiver_in_time (w : NoticeLaw) (x : CourtSteps) (r : NoticeResult)
    (ok : afterMail w x = some r) (authorized : r.maySueOnTheseTerms) : ¬r.expressWaiver := by
  obtain ⟨_,_,time,bar,_⟩ := (after_terms ..).1 ok
  intro yes
  have t := (time.mp authorized).2.2.2.1
  have l := (bar.mp yes).2.2.2.2
  omega
def noticeReading (w : NoticeLaw) : Reading CourtSteps NoticeResult :=
  ⟨w.text,afterMail w,NoticeBasis w,after_terms w⟩
end TaxLaw.LiteralLaw
