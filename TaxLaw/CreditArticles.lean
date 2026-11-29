import TaxLaw.FamilyWorksheet
namespace TaxLaw.FilingCredit
open Lean
open SourceReading

-- These bindings replace the earlier single-subissue drafts. Outcome
-- is conditional on exact applicability of this version and the
-- taxpayer and computation domain. No effect is returned by a draft
-- when "governing" is unknown. A calculation error is not zero.
def denial24 (q : Worksheet) :=
  (derive24 q).barredChild || (derive24 q).period == .otherShort

theorem section24_denial (x : Worksheet) (d : denial24 x) :
    childTax (derive24 x) = .ok noChild := by
  unfold denial24 at d
  simp only [childTax,d,↓reduceIte]; rfl

def section24 : Article "US:24" :=
  ⟨SourceReading.checked coherent denial24 (fun q => childTax (derive24 q)) (fun _ => .ok noChild)
    (fun q => childTax (derive24 q)) (by
      intro q _
      split
      · exact section24_denial q (by assumption)
      · rfl)⟩

def section32 : Article "US:32" :=
  ⟨SourceReading.checked coherent (fun q => !clearFor32 q) raw32 (fun _ => 0) result32
    (fun x _ => by cases h : clearFor32 x <;> simp [result32,h])⟩

def amountCA (c : CreditCA) (r : California.Refundables) : Int :=
  match c with | .earned => r.eitc | .young => r.young | .foster => r.foster
def requestCA (c : CreditCA) (q : CAReview) : Except String Int :=
  (reviewedCA q).map (amountCA c)

-- These overrides concern the credit itself. They do not waive
-- an independent duty to produce identification.
def denialCA (c : CreditCA) (q : CAReview) :=
  barredCA q || q.income.investments > 4814 || q.income.daysInCalifornia < 183 ||
    (c == .young && !q.income.childUnderSix)

def approvedCA (q : CAReview) := !outsideCA q

theorem denied_yields_zero (c : CreditCA) (q : CAReview)
    (admission : approvedCA q) (denied : denialCA c q) :
    requestCA c q = .ok 0 := by
  have valid : outsideCA q = false := by simpa [approvedCA] using admission
  have null : amountCA c {} = 0 := by cases c <;> rfl
  unfold requestCA reviewedCA
  simp only [valid,Bool.false_eq_true,↓reduceIte,posted_factor_once]
  by_cases bar : barredCA q = true
  · simp [bar,Except.map,null]
  simp only [bar,Bool.false_eq_true,↓reduceIte,Except.map]
  simp [denialCA,bar] at denied
  rcases denied with (high | few) | ⟨young,none⟩
  · rw [California.investment_cutoff (c := stateIncome q) _ _ _ high,null]
  · have sh : (stateIncome q).daysInCalifornia < 183 := few
    simp [California.refundables,sh,null]
  · subst c
    simp only [amountCA,young_requires_child _ _ _ (stateIncome q) (.inl none)]

def familyCA (c : CreditCA) : LocalReading.Reading :=
  SourceReading.checked approvedCA (denialCA c) (requestCA c) (fun _ => .ok 0) (requestCA c)
    (by
      intro q ok
      split
      · exact denied_yields_zero c q ok (by assumption)
      · rfl)

def section17052 : Article "CA:17052" := ⟨familyCA .earned⟩
def section170521 : Article "CA:17052.1" := ⟨familyCA .young⟩
def section170522 : Article "CA:17052.2" := ⟨familyCA .foster⟩

theorem federal_application (x : Worksheet) (g : Option Bool) :
    section32.rule.run (Subject.mk g x) = .effect (result32 x) ↔
      g = some true ∧ coherent x := (requires_basis _ _ _).1

theorem state_requires_law (c : CreditCA) (x : CAReview) :
    (familyCA c).run (Subject.mk none x) = Decision.review := rfl
end TaxLaw.FilingCredit
