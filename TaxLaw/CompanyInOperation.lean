import TaxLaw.OneLimitPerIssuer
import TaxLaw.GroupValuation
namespace TaxLaw.StockExclusionLaw
open Lean
open QSBS (AssetPeriod Stock Purchase Totals)
def amountsOK (p : AssetPeriod) :=
 p.liabilities≤p.total && p.workingCapital+(p.active.map Prod.snd).sum+
  p.portfolioNonSubsidiaries+p.inactiveRealEstate ≤ p.total
def activities (p : AssetPeriod) := if amountsOK p then some (QSBS.active p) else none
def EligibleUse (p : AssetPeriod) :=
 p.type=.domesticC ∧ (p.specializedSBIC ∨ (p.total>0 ∧
   5*(2*QSBS.activeAmount p+QSBS.working p)≥8*p.total ∧
   10*p.portfolioNonSubsidiaries+p.liabilities ≤ p.total ∧
   10*p.inactiveRealEstate ≤ p.total))
theorem period_qualifies (p : AssetPeriod) (v : Bool) :
 activities p=some v ↔ amountsOK p ∧ (v=true ↔ EligibleUse p) := by
 cases v <;>simp [activities,amountsOK,EligibleUse,QSBS.active] <;> grind

inductive SpecialUse where
 | preparatory (futureQualified startup195 domestic174A foreign174 house41 : Bool) (receipts : Nat)
 | investment (qualifiedWorking reservedExpectedTwoYears : Bool)
 | rights (softwareProducingActiveRoyalties : Bool)
 | realty (ownDealOrRent otherwiseUsedInQualifiedOperations : Bool)
 deriving Repr,ToJson,FromJson
def used : SpecialUse → Bool
 | .preparatory q s d f h n=>Norms.preliminary q s d f h n
 | .investment w r=>Norms.reserveUse w true r
 | .rights g=>g
 | .realty a b=> !a && b
def ConsideredActive : SpecialUse → Prop
 | .preparatory q s d f h _ =>q ∧ (s∨d∨f∨h)
 | .investment w r=>w∨r
 | .rights g=>g
 | .realty a b=> ¬a ∧ b
theorem without_revenue (p : SpecialUse) (v : Bool) :
 some (used p)=some v ↔ (v=true ↔ ConsideredActive p) := by
 cases p <;>cases v <;> simp [used,Norms.reserveUse,Norms.preliminary,ConsideredActive] <;>grind

/-- Include §304(a) deemed redemptions at the statutory amount.
    Reason fields require findings under 26 CFR §1.1202-2(d). -/
def reliable (p : Purchase) :=
 p.day.valid && p.allOutstandingValueBefore>0 && p.value≤p.allOutstandingValueBefore &&
 (!p.related || (p.relatedHoldingsBefore>0 && p.value≤p.relatedHoldingsBefore &&
     p.relatedHoldingsBefore≤p.allOutstandingValueBefore)) &&
 (match p.reason with
  | .death d _ => d.valid && (ISO.afterMonths d 45).valid
  | _=>true)
def coveredRedemptions (s : Stock) :=
 s.issued.valid && !(s.issued.month==2 && s.issued.day==29) && s.purchases.all reliable
def buybacks (s : Stock) := QSBS.aggregate s.issued
def tooMany (s : Stock) := QSBS.barred (buybacks s true s.purchases)
    (buybacks s false s.purchases) s.openingValueBeforeRedemptions
def reds (s : Stock) := if coveredRedemptions s then some (tooMany s) else none
def OverBounds (s : Stock) :=
 let a:=buybacks s true s.purchases
 let b:=buybacks s false s.purchases
 (a.paid>10000 ∧ 50*a.num>a.den) ∨ (b.paid>10000 ∧ 50*b.num>b.den ∧ 20*b.value>s.openingValueBeforeRedemptions)
theorem bought_too_much (s : Stock) (v : Bool) :
 reds s=some v ↔ coveredRedemptions s ∧ (v=true ↔ OverBounds s) := by
 have e : tooMany s=true ↔ OverBounds s:=QSBS.redemption_tests (buybacks s true s.purchases) (buybacks s false s.purchases) s.openingValueBeforeRedemptions
 cases v <;>simp [reds] <;>grind

def ready (s : Stock) :=
 !s.periods.isEmpty && s.periodsCoverSubstantiallyAll && s.periods.all (fun p=>activities p==some true)
def qualified (current : Bool) (s : Stock) : Option Bool :=
 (issued current s).bind fun fromIssuer=>
  if !fromIssuer then some false
  else (reds s).bind fun disallowed =>
    if disallowed then some false else if ready s then some true else none

/-- A failed period alone need not defeat "substantially all". -/
def eligible (current : Bool) (s : Stock) :=
 issuer current s ∧ coveredRedemptions s ∧ ¬OverBounds s ∧
   s.periods≠[] ∧ s.periodsCoverSubstantiallyAll ∧ ∀ p∈s.periods,amountsOK p ∧ EligibleUse p
theorem all_findings (v : Bool) (s : Stock) (b : Bool) :
 qualified v s=some b ↔ issueWindow s ∧
 (if b then eligible v s else ¬issuer v s ∨ coveredRedemptions s ∧ OverBounds s) := by
 have t : tooMany s=true ↔ OverBounds s:=QSBS.redemption_tests (buybacks s true s.purchases) (buybacks s false s.purchases) s.openingValueBeforeRedemptions
 have w : ready s=true ↔
      s.periods≠[] ∧ s.periodsCoverSubstantiallyAll ∧ ∀ p∈s.periods,amountsOK p ∧ EligibleUse p:=by
   simp [ready,period_qualifies,and_assoc]
 have e : eligible v s ↔ issuer v s ∧ coveredRedemptions s ∧ ¬tooMany s ∧ ready s := by
   rw [t,w];rfl
 cases b <;> simp only [Bool.false_eq_true,↓reduceIte,e,←t,qualified,issued,reds]
 all_goals
   by_cases iw:issueWindow s <;>simp [iw]
   cases issuer v s <;>simp
   by_cases r:coveredRedemptions s <;>simp [r]
   all_goals cases tooMany s <;>simp

def yearsOld (older : Bool) : AssetPeriod :=
 ⟨.domesticC,false,100,10,[(.other,28)],53,older,9,10⟩
end TaxLaw.StockExclusionLaw
