import TaxLaw.SalesAppeal
namespace TaxLaw.LiteralLaw
open Lean
inductive AllPeriods : List InterestPiece → List InterestRight → Prop where
  | nil : AllPeriods [] []
  | cons : InterestTerms .sales x v → AllPeriods xs vs → AllPeriods (x::xs) (v::vs)

def Selections (x : Challenge) (r : JudgmentAccount) :=
  PreventBasis .sales x.injunction r.injunction ∧
  PriorBasis ⟨.determined,.articleAt 6901⟩ (recoveryCase x) r.suitBar ∧
  NoticeBasis (.waiver 6901) x.steps r.afterMailing ∧
  SilentClaim (.board true false) x.steps r.beforeMailing ∧
  PaidOut .sales (salesAward x) r.distribution ∧
  AllPeriods x.illegalCollectionPortions r.interestOnEnteredPortionsOnly ∧
  JudgmentBasis ⟨.board,false,.amount⟩ (salePlaintiff x) r.limitsOnJudgment ∧
  (r.meetsSpecifiedLocalTests ↔ mayReach x) ∧ issuesAccounted x

theorem every_interest_period (xs : List InterestPiece) (rates : List InterestRight)
    (ok : xs.mapM (rateFor .sales) = some rates) :
    AllPeriods xs rates := by
  induction xs generalizing rates with
  | nil => simp at ok;subst rates;constructor
  | cons h ts ih =>
    rw [List.mapM_cons] at ok
    cases a : rateFor .sales h <;> cases b : ts.mapM (rateFor .sales) <;> simp [a,b] at ok
    subst rates
    exact .cons ((basis_and_period ..).1 a) (ih _ b)

theorem seven_rules (x : Challenge) (r : JudgmentAccount) (ran : salesJustice x = .ok r) :
    Selections x r := by
  unfold salesJustice at ran
  cases a : afterMail (.waiver 6901) x.steps <;> simp [a] at ran
  cases b : silent (.board true false) x.steps <;> simp [b] at ran
  by_cases c : issuesAccounted x ∧ goodRecord x.grounds
  · cases d : x.illegalCollectionPortions.mapM (rateFor .sales) <;>
      simp [c.1,c.2,d,Pure.pure,Except.pure] at ran
    subst r
    refine ⟨(proceedings ..).1 rfl,(refund_prerequisite ..).1 rfl,
        (after_terms ..).1 a,(silence_terms ..).1 b,(allocates_first ..).1 rfl,
        every_interest_period _ _ d,(judgment_parties ..).1 rfl,Iff.rfl,c.1⟩
  · cases g : issuesAccounted x <;> cases t : goodRecord x.grounds <;> simp [g,t,Bind.bind,Except.bind] at *
end TaxLaw.LiteralLaw
