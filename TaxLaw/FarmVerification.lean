import TaxLaw.FarmReturn
namespace TaxLaw.Growers
open Lean
open TaxCode.Individual Personal

-- Valid for every 2025 return using a reviewed QBI book, including
-- automatic itemization. Relate the ACTUAL chosen lines to 8995-A.
theorem chosen_deduction (x : Input) (q : QBI.Account) (v : Output)
    (h : calculate (QBI.withBook x (some q)) = .ok v) :
    let y := v.federal.line
    ∃ f g, let d := QBI.worksheet f (max 0 (y.agi - y.deduction - y.belowTheLine)).toNat g q
      v.federal.audit.qualifiedBusinesses? = some d ∧ y.qbiDeduction = d.total ∧
        v.netTax = y.netTax + v.california.netTax := by
  obtain ⟨p,i,_,rfl⟩ := charged_return _ _ h
  exact ⟨(withScheduleCQbi p.h).filing,(B.netCapitalGain (withScheduleCQbi p.h)).toNat,rfl,rfl,rfl⟩

theorem file_checks (f : Farm) (r : Joint) (ok : file f = .ok r) :
    admissible f ∧ ∃ b p v d, distribute f.seller = .ok b ∧
      calculate (claim f p (designated f.seller f.reported)) = .ok v ∧
      v.federal.audit.qualifiedBusinesses? = some d ∧ r = result f b p v d ∧
      proper (totalSales f) (qualifying f.seller f.reported) (expenses f p) (portion f p) ∧
      (f.directAllocation? = none → (d.before:Int) < B.qbiThreshold p.h.filing) := by
  unfold file at ok
  cases coop : distribute f.seller <;> simp only [coop,Bind.bind,Except.bind] at ok <;> try contradiction
  rename_i b
  split at ok <;> try contradiction
  cases owner : prepare (SoleTips.seed (singleTrade f)) <;> simp only [owner] at ok <;> try contradiction
  rename_i p
  split at ok <;> try contradiction
  cases tax : calculate (claim f p (designated f.seller f.reported)) <;>
    simp only [tax] at ok <;> try contradiction
  rename_i v
  cases a : v.federal.audit.qualifiedBusinesses? <;> simp only [a] at ok <;> try contradiction
  rename_i d
  split at ok <;> try contradiction
  refine ⟨?_,b,p,v,d,?_,tax,a,(Except.ok.inj ok).symm,?_,?_⟩ <;> grind

theorem reconciles_1040_540 (f : Farm) (r : Joint) (h : file f = .ok r) :
    r.owner.netTax = r.owner.federal.line.netTax + r.owner.california.netTax ∧
    r.notified*100 ≤ r.cooperativeCents.passedToPatrons ∧
    ∃ d, r.owner.federal.audit.qualifiedBusinesses? = some d ∧
      r.owner.federal.line.qbiDeduction = d.underA+d.cooperativeG ∧
      d.cooperativeG = min r.notified (d.before-d.underA) ∧
      d.cooperativeG + r.lostNotCarried = r.notified := by
  obtain ⟨_,b,p,v,d,k,c,a,rfl,_,_⟩ := file_checks f r h
  obtain ⟨s,g,calcSheet,line,both⟩ := chosen_deduction _ _ v c
  let t := (max 0 (v.federal.line.agi - v.federal.line.deduction - v.federal.line.belowTheLine)).toNat
  have w : d = QBI.worksheet s t g (book (crop f p) (designated f.seller f.reported)) :=
    Option.some.inj (a.symm.trans calcSheet)
  have m : d.cooperativeG = min (designated f.seller f.reported) (d.before-d.underA) := by rw [w]; rfl
  have used := (sum_is_covered f.seller b k).1
  have bound := (timely_written f.seller f.reported).1
  refine ⟨both,by simp only [result,used]; exact bound,d,a,?_,m,?_⟩
  · rw [w]
    exact line
  · simp only [result]; omega

theorem only_common_year (f : Farm) (r : Joint) (ok : file f = .ok r)
    (award : f.reported.writtenAllocation > 0) :
    f.reported.paymentReceived.year = 2025 ∧ f.reported.noticeReceived.year = 2025 := by
  have d := (file_checks f r ok).1
  simp [admissible,commonYear] at d; grind
end TaxLaw.Growers
