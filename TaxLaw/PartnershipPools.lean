import TaxLaw.WhenCreditsArePassive
namespace TaxLaw.BarrierLaw
open Lean
open Passive
inductive Person469
 | individual | trustOrEstate | closeOrService | formerlyCloseOrService
 | regulatedInvestmentCompany | other
 deriving Repr,DecidableEq,FromJson,ToJson
-- §469(f)(2) follows pre-change losses and credits. §469(k)(4)
-- extends to the specific §851(h) items of a RIC.
structure Access where
 taxpayer : Person469
 priorItemPreviouslySubject : Bool
 itemFromQualified851hHolding : Bool
 deriving Repr,FromJson,ToJson
def subject (x : Access) :=
 match x.taxpayer with
 | .formerlyCloseOrService=>x.priorItemPreviouslySubject
 | .regulatedInvestmentCompany=>x.itemFromQualified851hHolding
 | .other=>false
 | _=>true
theorem applied_to_item (x : Access) (v : Bool) :
 some (subject x)=some v ↔ (v=true ↔
  x.taxpayer∈[.individual,.trustOrEstate,.closeOrService] ∨
  (x.taxpayer=.formerlyCloseOrService ∧ x.priorItemPreviouslySubject) ∨
  (x.taxpayer=.regulatedInvestmentCompany ∧ x.itemFromQualified851hHolding)) := by
 rw [Option.some.injEq,Eq.comm,Bool.eq_iff_iff]
 cases h:x.taxpayer <;>simp [subject,h]
structure PublicShare where
 establishedMarket : Bool
 readilySecondaryOrEquivalent : Bool
 receipts : Nat
 lossIncludingCarry : Nat
 creditKind : Credit
 allowableCredit : Nat
 attributableRegularTax : Nat
 onlyOneIssuerOneCreditAndContinuing : Bool
 deriving Repr,FromJson,ToJson
def perIssuer (x : PublicShare) :=
 if (x.establishedMarket || x.readilySecondaryOrEquivalent) && x.onlyOneIssuerOneCreditAndContinuing
 then some (ptpPool x.receipts x.lossIncludingCarry,
      ptpExcessToGroup x.creditKind x.attributableRegularTax x.allowableCredit)
 else none
theorem no_rental_allowance (x : PublicShare) (v : (Nat × Nat) × Nat) :
 perIssuer x=some v ↔ (x.establishedMarket ∨ x.readilySecondaryOrEquivalent) ∧
 x.onlyOneIssuerOneCreditAndContinuing ∧ v.1.1+x.lossIncludingCarry=v.1.2+x.receipts ∧
 min v.1.1 v.1.2=0 ∧
 v.2=(if x.creditKind=.rehabilitation ∨ x.creditKind=.housing
     then x.allowableCredit-x.attributableRegularTax else 0) := by
 rcases v with ⟨⟨a,b⟩,c⟩
 simp [perIssuer,ptpPool,ptpExcessToGroup];grind
def tradedPart (k : Credit) : PublicShare:=⟨false,true,7200,3100,k,5100,840,true⟩
-- Implement the *express* California adoption dates, without
-- drawing an inference about a person's coverage from §24692(h).
def californiaPeriods (company : Bool) (year : Nat) :=
 (decide (year≥1987),company && year≥1990,decide (year≥2020))
theorem express_dates (company : Bool) (year : Nat) (v : Bool × Bool × Bool) :
 some (californiaPeriods company year)=some v ↔
  (v.1 ↔ 1987≤year) ∧ (v.2.1 ↔ company ∧ 1990≤year) ∧ (v.2.2 ↔ 2020≤year) := by
 rcases v with ⟨a,b,c⟩
 simp [californiaPeriods];grind
end TaxLaw.BarrierLaw
