import TaxLaw.SingleRuleBinding
import TaxLaw.DecideSection

namespace TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw
variable {α : Type}

/-- The first conclusion gives the ordinary effect or is displaced by
    an exception. The second gives the exceptional effect, if triggered.
    The two tests are inferred from the actual Article's predicates. -/
def singleArticle (r : LocalReading.Reading) (report : r.spec.Effect → α)
    (a : DecidablePred r.spec.applies) (e : DecidablePred r.spec.exception) (x : r.spec.Case) :
    List (Norm α) :=
  letI := a x
  letI := e x
  [clause (r.spec.applies x) (r.spec.exception x) (report (r.spec.ordinary x)),
   clause (r.spec.applies x ∧ r.spec.exception x) False (report (r.spec.special x))]

theorem singleArticle_iff (r : LocalReading.Reading) (report : r.spec.Effect → α)
    (a : DecidablePred r.spec.applies) (e : DecidablePred r.spec.exception) (x : r.spec.Case) (v : α) :
    let pair := (singleArticle r report a e x).map judge
    (pair = [.unmet,.unmet] ↔ ¬r.spec.applies x) ∧
    (pair = [.enacted v,.unmet] ↔ r.spec.applies x ∧ ¬r.spec.exception x ∧ report (r.run x) = v) ∧
    (pair = [.excepted,.enacted v] ↔ r.spec.applies x ∧ r.spec.exception x ∧ report (r.run x) = v) := by
  obtain ⟨_,h,g⟩ := r.correct x
  by_cases on : r.spec.applies x
  · by_cases ex : r.spec.exception x
    · simp [singleArticle,judge,clause,on,ex,g on ex]
    · simp [singleArticle,judge,clause,on,ex,h on ex]
  · simp [singleArticle,judge,clause,on]
end TaxLaw.SingleDecisionsLaw
