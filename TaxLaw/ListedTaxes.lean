import TaxLaw.ListedInvestment
import TaxLaw.Imposition
namespace TaxLaw.Lists
open Lean
open Investment TaxCode.Individual

theorem investment_on_1040 (x : Personal.Input) (p : Personal.Prepared) (itemize : Bool)
    (l : Ledger) (ledger : x.investment = some l) (only : x.otherInvestmentNet = 0) :
    let us := (Personal.federal x p itemize).line
    let m := adjusted us.agi p.events.excludedWages 0
    let threshold := A.niitThreshold p.h.filing
    let b := min (net l) (m-threshold).toNat
    read (.quantity .lesser) [2,3] (pair 2 3 (net l) (m-threshold).toNat) =
      .resolved (.amount ⟨b,1⟩) ∧ us.niit = dollars b := by
  have h := Imposition.on_form_1040 x p itemize l ledger only
  exact ⟨smaller_pair ..,h⟩

def businessEvidence (s : Source) : Evidence :=
  ⟨some true,.checks [(23,some (s == .passive469)),(24,some (s == .trading475))]⟩

theorem businesses (s : Source) (x : Nat) :
    let pass := s == .passive469 || s == .trading475
    read (.logic .anyOf) [23,24] (businessEvidence s) = .resolved (.test (.condition pass)) ∧
      income ⟨.business x s,false⟩ = if pass then x else 0 := by
  cases s <;> exact ⟨by decide +kernel,rfl⟩

def corporateExceptions (k : Corp.Regime) : Evidence :=
  ⟨some true,.checks [(3,some (k == .savings594)),(4,some (k == .insuranceL)),
                       (5,some (k == .investmentM))]⟩

theorem corporate_exclusion (k : Corp.Regime) :
    read (.logic .barsAny) [3,4,5] (corporateExceptions k) = .resolved (.test .exceptionApplies) ↔
      k = .savings594 ∨ k = .insuranceL ∨ k = .investmentM := by
  cases k <;> decide +kernel

theorem no_ordinary_1120 (c : Corp.Corporation2025)
    (h : read (.logic .barsAny) [3,4,5] (corporateExceptions c.us.liability.regime) =
      .resolved (.test .exceptionApplies)) :
    Corp.calculate c = .error Corp.specialReturn := by
  apply Imposition.other_return
  rcases (corporate_exclusion _).mp h with a | a | a <;>
    simp [Imposition.ordinaryCorp,a]

-- The §11(c) list has no converse. A foreign corporation that
-- misses all three exclusions still requires §882 treatment.
theorem foreign_ordinary (x : Imposition.Company) (foreign : x.facts.domestic = false)
    (ordinary : x.facts.regime = .ordinary) :
    read (.logic .barsAny) [3,4,5] (corporateExceptions x.facts.regime) = .review ∧
      Imposition.corporate x = .subjectTo882 := by
  rw [ordinary]
  exact ⟨by decide +kernel,by simp [Imposition.corporate,Imposition.ordinaryCorp,
    Imposition.refer,ordinary,foreign]⟩
end TaxLaw.Lists
