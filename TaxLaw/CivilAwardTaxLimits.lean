import TaxLaw.PublicationReturnPeriod
import TaxLaw.DamageAwards
namespace TaxLaw.EntityIncomeLaw
open Lean
def caseSection (c : Accounts.Claim) : Nat :=
   match c.injury with
   | .patent => 24675
   | .contract | .fiduciary => 24677
   | .antitrust => 24678

/-- The prior-year schedule covers the actual infringement or
    injury period. For §24677 the recomputation includes property
    deductions only against actual operation income. The current
    tax entered is attributable to the disputed part alone. -/
def awardEligibility (code : Nat) (s : Accounts.Claim) :=
    code == caseSection s && Accounts.eligibleClaim s

theorem awards_and_settlements (code : Nat) (s : Accounts.Claim) (b : Bool) :
   some (awardEligibility code s) = some b ↔ (b ↔ s.civilAction ∧
     ((code=24675 ∧ s.injury = .patent ∧ s.USPatentCompensation ∧ s.awardNotSettlement) ∨
      (code=24677 ∧ Accounts.breach s ∧ s.corporation ∧ s.awardNotSettlement ∧ 3000 ≤ s.awardWhole) ∨
      (code=24678 ∧ s.injury = .antitrust ∧ s.corporation ∧ s.underClayton4 ∧
        s.taxableYearEnd>19610623 ∧ s.awardOrSettlementDay>19610623 ∧ s.realizedDay>19610623))) := by
   cases h : s.injury <;> simp [awardEligibility,caseSection,Accounts.eligibleClaim,Accounts.breach,h] <;> grind

def awardSchedule (code : Nat) (s : Accounts.Litigation) :=
   code == caseSection s.facts && (Accounts.litigation s).toOption.isSome

def reconstructedTax (code : Nat) (s : Accounts.Litigation) :=
   if awardSchedule code s then some (Accounts.capAward s) else none

theorem recomputed_limit (code : Nat) (p : Accounts.Litigation) (n : Nat) :
    reconstructedTax code p=some n ↔ awardSchedule code p ∧
    let current := p.currentAttributableTax
    let prior := (p.prior.map Accounts.AnnualIncrease.attributableIncrease).sum
    (¬Accounts.eligibleClaim p.facts ∧ n=current) ∨
    (Accounts.eligibleClaim p.facts ∧ n≤current ∧ n≤prior ∧ (n=current ∨ n=prior)) := by
    simp [reconstructedTax,Accounts.capAward]; grind

def extraMonth (p : Nat × Nat) :=
   if p.1<p.2 then some (Accounts.counted p.1 p.2) else none

theorem fractional_month (p : Nat × Nat) (n : Nat) :
    extraMonth p = some n ↔
        p.1<p.2 ∧ ((2*p.1≤p.2 ∧ n=0) ∨ (p.2<2*p.1 ∧ n=1)) := by
    simp [extraMonth,Accounts.counted];grind

def litigationCase (code : Nat) : Accounts.Litigation :=
    if code==24677 then Accounts.damages 3000
    else ⟨⟨if code==24675 then .patent else .antitrust,code==24675,code==24675,true,true,code==24678,
     20250307,20250402,20251231,2700,0,0⟩,[⟨2023,3,900,55⟩,⟨2024,6,1800,140⟩],239,true⟩

deriving instance Repr, ToJson, FromJson for Accounts.ContractPrice

def contract483 (p : Accounts.ContractPrice) :=
    p.moreThanOneYear && !p.priceKnownAtMost3000 && !p.otherPricing1273or4 &&
      !p.patentContingent && !p.purchaser163b

theorem interest_and_family_price (x : Accounts.ContractPrice) (v : Nat × Nat) :
   some (Accounts.missingInterest x) = some v ↔
     (¬contract483 x ∧ v=(0,0)) ∨
     (contract483 x ∧ v.1=x.salesPaymentsAfterSixMonths-x.presentValueCoveredPaymentsPlusInterest ∧
      v.2=(if x.landWithinFamily ∧ ¬x.nonresidentAlien
        then min x.priceNow (500000-x.samePairPriorYearToDate) else 0)) := by
   cases v; simp [Accounts.missingInterest,contract483]; grind
end TaxLaw.EntityIncomeLaw
