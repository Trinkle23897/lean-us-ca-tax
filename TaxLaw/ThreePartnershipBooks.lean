import TaxLaw.PartnershipAssessment
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Predecessor PublicInterest QualificationYear Classification)
structure Trading where
  established : Bool
  secondaryMarket : Bool
  ric851a : Bool
  allowedCommodityFirm : Bool
  earlier : Past
  items : List Flow
  cureFoundByAuthority : Bool
  cureTimely : Bool
  cureTermsAgreed : Bool
  federalElection : Predecessor
  firstConversion : Bool
  activeOwn : ActivePair
  activeSharesNotIncludedAbove : List ActivePair
  commonFactsIncludingPriorAnnualAmountsEstablished : Bool
  deriving Repr,ToJson,FromJson

/-- The comparative example has continuous annual periods. Missing
    periods are not affirmative evidence of qualifying income. -/
def requiredStarts (p : Past) : List Nat :=
 let first:=max 1988 p.sincePublicOfFirmOrPredecessor
 (List.range (p.taxYearBegins-first)).map (first+·)
def compareOK (x : Trading) :=
 let y:=x.earlier.taxYearBegins
 (y==2025 || y==2026) && x.commonFactsIncludingPriorAnnualAmountsEstablished &&
 (!Conform.grandfather x.federalElection || x.earlier.sincePublicOfFirmOrPredecessor≤1998) &&
 (x.earlier.grossYearsIncludingPredecessors.map Prod.fst == requiredStarts x.earlier)
def sharedStatus (x : Trading) (amt : Nat × Nat) (prev : Bool) : PublicInterest :=
 let a:=activeAcross (x.activeOwn,x.activeSharesNotIncludedAbove)
 ⟨x.established,x.secondaryMarket,x.ric851a,x.allowedCommodityFirm,prev,
  ⟨amt.2,amt.1,x.cureFoundByAuthority,x.cureTimely,x.cureTermsAgreed⟩,
  x.federalElection,x.firstConversion,a.1,a.2,x.commonFactsIncludingPriorAnnualAmountsEstablished⟩
structure Under7704 where
  qualified : Nat
  base : Nat
  treatment : Classification
  deriving Repr,DecidableEq,ToJson
def underCode (j : Adoption) (x : Trading) : Option Under7704 := do
  guard (compareOK x)
  let prev ← pastOK x.earlier
  let (q,n) ← amounts j (x.earlier.taxYearBegins,x.items)
  let t ← statusFor (sharedStatus x (q,n) prev)
  return ⟨q,n,t⟩
def CalculatedYear (j : Adoption) (x : Trading) (v : Under7704) :=
 compareOK x ∧ amounts j (x.earlier.taxYearBegins,x.items)=some (v.qualified,v.base) ∧
 ∃ h, pastOK x.earlier=some h ∧ TaxedAs (sharedStatus x (v.qualified,v.base) h) v.treatment
theorem one_book (j : Adoption) (x : Trading) (v : Under7704) :
    underCode j x=some v ↔ CalculatedYear j x v := by
  cases v
  cases test:compareOK x <;> simp [test,guard,underCode,CalculatedYear,Option.bind_eq_some_iff,←no_double_treatment] <;> grind
theorem three_agree (x : Trading) :
  underCode .californiaPersonal x=underCode .federal x ∧
  underCode .californiaCorporate x=underCode .codeAt2025 x ∧
  (x.earlier.taxYearBegins=2025 → underCode .californiaCorporate x=underCode .federal x) := by
  let y:=x.earlier.taxYearBegins
  have eq (a b : Adoption) (h : ∀ i, qualifiesAs a y i=qualifiesAs b y i) :
      underCode a x=underCode b x := by
    have amt : amounts a (x.earlier.taxYearBegins,x.items)=amounts b (x.earlier.taxYearBegins,x.items) := by
      unfold amounts
      dsimp only
      exact congrArg (fun n => if y≥2025 && x.items.all (fun t => validCategory t.1)
                        then some (n,ledgerGross x.items) else none) (same_ledger _ _ _ h x.items)
    rw [underCode,underCode,amt]
  have c:=eq _ _ (fun i => (two_conformities y i).2.1)
  exact ⟨eq _ _ (fun i => (two_conformities y i).1),c,
     fun t => c.trans (eq _ _ (fun i => (two_conformities y i).2.2 t)).symm⟩
end TaxLaw.ConstructionLaw
