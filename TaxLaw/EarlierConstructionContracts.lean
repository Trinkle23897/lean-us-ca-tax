import TaxLaw.ResidentialConstructionMethod
namespace TaxLaw.AnnualTaxLaw
open Lean
inductive PriorContractLaw where
  | act1986 | act1987 | act1988 | act1989
  deriving Repr,ToJson,FromJson,DecidableEq

def priorWindows : PriorContractLaw → Nat × Nat
  | .act1986 => (19860228,19870101)
  | .act1987 => (19871013,19900101)
  | .act1988 => (19880620,19900101)
  | .act1989 => (19890710,19900101)

structure OldContract where
  amendment : PriorContractLaw
  signed : Nat
  entryYearStart : Nat
  adjustedYearStart : Nat
  completionYearStart : Nat
  /-- Positive for underreporting, negative for overreporting, solely from
      the applicable federal-state difference. One adjustment per origin year. -/
  correction : Int
  deriving Repr,ToJson,FromJson

structure AsReported where
  adjustment : Int
  regularYear : Nat
  lookBackYear : Nat
  deriving Repr,ToJson,DecidableEq

def timingCorrection (p : OldContract) : Option AsReported :=
  let w := priorWindows p.amendment
  if w.1<p.signed && p.entryYearStart<w.2 && p.correction != 0 &&
      (if p.amendment==.act1986 then p.adjustedYearStart==p.entryYearStart
       else p.adjustedYearStart<19900101) then
    some ⟨p.correction,p.completionYearStart,p.adjustedYearStart⟩
  else none

theorem attributed_to_origin_year (p : OldContract) (v : Option AsReported) :
    some (timingCorrection p)=some v ↔
      Rules.Clauses (p.signed>(priorWindows p.amendment).1 ∧ p.entryYearStart<(priorWindows p.amendment).2 ∧
        (p.amendment=.act1986 → p.adjustedYearStart=p.entryYearStart) ∧
        (p.amendment≠.act1986 → p.adjustedYearStart<19900101))
        (p.correction=0) none (some ⟨p.correction,p.completionYearStart,p.adjustedYearStart⟩) none v := by
  by_cases t : p.amendment=.act1986 <;> simp [timingCorrection,t,Rules.Clauses] <;> grind

structure ContractElection where
  entry : Nat
  taxYearEnds : Nat
  validEarlyElection : Bool
  changeUnderSection : Bool
  deriving Repr,ToJson,FromJson

structure ContractOverrides where
  tcjaChangesAndExemption : Bool
  consented481 : Bool
  federalGeneralEffectiveDate : Bool
  federalContractAmendments143 : Bool
  deriving Repr,ToJson,DecidableEq

def contractDates (q : ContractElection) : Option ContractOverrides :=
  if q.taxYearEnds<q.entry then none else
    let active := q.entry≥20190701 || (q.validEarlyElection && q.entry≥20180101 && q.taxYearEnds>20180101)
    some ⟨active,q.changeUnderSection,false,false⟩

theorem entry_and_elected_year (q : ContractElection) (v : ContractOverrides) :
    contractDates q=some v ↔ q.entry≤q.taxYearEnds ∧
    (v.tcjaChangesAndExemption=true ↔ 20190701≤q.entry ∨
      (q.validEarlyElection ∧ 20180101≤q.entry ∧ 20180101<q.taxYearEnds)) ∧
    v.consented481=q.changeUnderSection ∧ ¬v.federalGeneralEffectiveDate ∧ ¬v.federalContractAmendments143 := by
  rcases v with ⟨a,b,c,d⟩
  simp [contractDates];grind
end TaxLaw.AnnualTaxLaw
