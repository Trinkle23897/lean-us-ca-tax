import TaxLaw.AssessmentRules
namespace TaxLaw.Assess
open Lean
-- Joint computations use the same entries that were checked against
-- the printed sections. Context remains an explicit premise.
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence ⟨c,some true,q⟩ = .effect v
theorem accepted (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).permits v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect];simp [program,library,ByText.Group.program]
def claimedCodes := [Code.claimedIncome,Code.stateRight]
def RestoredTogether (q : PaidBack) (r : CreditReturn) :=
   ∃ p, Personal.prepare q.household = .ok p ∧
     let a := Personal.compute q.household p
     let b := currentWith q p
     Gives .claimedIncome (.restored (twoYears false q a b)) (.restoration r.federal.legalOrder) ∧
     Gives .stateRight (.restored (twoYears true q a b)) (.restoration r.state.legalOrder) ∧
      BothLaws q a b r
theorem both_claim_rules (q : PaidBack) (r : CreditReturn) (ok : restoredHousehold q = .ok r) :
    RestoredTogether q r := by
  obtain ⟨p,h,t⟩ := refigured_together _ _ ok
  refine ⟨p,h,?_,?_,t⟩
  · simpa [accepted,findRule,ByText.fromRule] using t.1
  · simpa [accepted,findRule,ByText.fromRule] using t.2.1

def residenceCodes := [Code.place,.notResident,.mixedYear,.presumption]
def reportedAt (x : YearHere) (p : Leg) (r : Residency.Finding) (here : Bool) :=
     during x.presumption p = some here ∧ r.resident = some here ∧
       Gives .place (.leg p) (.resident r) ∧
       Gives .notResident (.nonresidency ⟨x.presumption,p⟩) (.nonresident (!here))
def DatedReturns (x : Employment) (r : EmploymentResult) :=
    let a := yearFacts x
    ResidencyFlow.file (employmentBook x) = .ok r.sourced ∧
    Gives .mixedYear (.yearHere a) (.partYear r.changedStateResidence) ∧
    Gives .presumption (.presume a.presumption) (.presumption (evidenceOrder a.presumption)) ∧
    ∀ p ∈ a.periods, ∃ res here, reportedAt a p res here

private theorem recordsPlace (a : Residency.Presumption) (p : Leg) (v : Bool)
    (done : during a p = some v) :
    localStatus p = some (Residency.determine 2025 (factsFor p)) ∧
     (Residency.determine 2025 (factsFor p)).resident = some v := by
  unfold during Residency.finalStatus at done
  by_cases d : legDates p <;> simp [d] at done
  have k : (Residency.determine 2025 (factsFor p)).resident = some v := by grind
  have l : Residency.determine 2025 (factsFor p) ≠ .review := by
     intro h;rw [h] at k;cases k
  exact ⟨by simp [localStatus,d,l],k⟩
theorem all_period_rules (x : Employment) (r : EmploymentResult) (ok : workYear x = .ok r) :
   DatedReturns x r := by
  obtain ⟨g,u,_⟩ := on_california_return _ _ ok
  refine ⟨u,?_,?_,?_⟩
  · rw [accepted];exact ⟨_,g,rfl⟩
  · simp [accepted,findRule,ByText.fromRule,←which_presumption]
  intro p hp
  have yes := g.2.1 p hp
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨found,here⟩ := recordsPlace _ _ _ h
  refine ⟨_,b,h,here,?_,?_⟩
  · simpa [accepted,findRule,ByText.fromRule] using (branches_of_residence ..).1 found
  · simp [accepted,findRule,ByText.fromRule,←by_complement,notHere,h]
end TaxLaw.Assess
