import TaxLaw.FirstContribution
namespace TaxLaw.ProtectedLaw
open Lean
-- Amounts count toward contract basis only as otherwise provided
-- in §72. No §219 deduction in the growth period. §4973(b)
-- uses excess net of timely §530A(d)(5) repayments.
structure BasisAndExcess where
 yearBegins : Nat
 yearAttaining18 : Nat
 general : Nat
 received6434 : Nat
 excluded128 : Nat
 otherExcludingRollovers : Nat
 indexedCap : Nat
 excessiveLastYear : Nat
 timelyCorrectionsThroughExtendedDeadline : Nat
 deriving Repr,ToJson,FromJson
structure Limits530 where
 ignoredForContractBasis : Nat
 countedUnderAnnualLimit : Nat
 under4973b : Nat
 deriving Repr,ToJson,DecidableEq
def overage (x : BasisAndExcess) : Option Limits530 :=
 let n:=x.excluded128+x.otherExcludingRollovers
 if x.yearBegins≥2026 && x.yearBegins<x.yearAttaining18 then
   some ⟨x.general+x.received6434+x.excluded128,n,n-x.indexedCap+x.excessiveLastYear-x.timelyCorrectionsThroughExtendedDeadline⟩
 else none
theorem three_different_bases (x : BasisAndExcess) (v : Limits530) :
 overage x=some v ↔ x.yearBegins>2025 ∧ x.yearAttaining18>x.yearBegins ∧
 v.ignoredForContractBasis=x.excluded128+x.general+x.received6434 ∧
 v.countedUnderAnnualLimit=x.otherExcludingRollovers+x.excluded128 ∧
 v.under4973b=x.excessiveLastYear+(v.countedUnderAnnualLimit-x.indexedCap)-x.timelyCorrectionsThroughExtendedDeadline := by
 cases v;simp [overage];grind

inductive YoungExit
 | trustee (direct sameBeneficiary successor530A able529A : Bool) (balance transferred : Nat)
 | excessContributedInGrowthPeriod (excessReturned netIncome : Nat)
 | deathSuccessor (stamp value basis : Nat) (toEstate : Bool)
 | ordinary
 deriving Repr,ToJson,FromJson
inductive Deemed
 | noDistributionAllowed
 | rolloverExcluded
 | excludedAndDistributeeAdditionalTax (principal tax : Nat)
 | ceasedBeneficiaryLastYear (day income : Nat)
 | ceasedSuccessorYearOfDeath (day income : Nat)
 deriving DecidableEq,Repr,ToJson
def before18 (ca : Bool) (p : Nat × YoungExit) : Option Deemed :=
 if p.1≥18 then none else some (match p.2 with
 | .ordinary => .noDistributionAllowed
 | .trustee d b t a total n =>
   if d && b && n==total && (t || (a && p.1==17)) then .rolloverExcluded else .noDistributionAllowed
 | .excessContributedInGrowthPeriod n e => .excludedAndDistributeeAdditionalTax n (if ca then 0 else e)
 | .deathSuccessor d v b estate => if estate then .ceasedBeneficiaryLastYear d (v-b)
                                    else .ceasedSuccessorYearOfDeath d (v-b))
def SpecialExit (ca : Bool) (p : Nat × YoungExit) (v : Deemed) : Prop :=
 p.1≤17 ∧ match p.2 with
 | .ordinary => v=.noDistributionAllowed
 | .trustee d b t a balance n =>
     if d ∧ b ∧ balance=n ∧ (t ∨ (p.1=17 ∧ a)) then v=.rolloverExcluded else v=.noDistributionAllowed
 | .excessContributedInGrowthPeriod n e => v=.excludedAndDistributeeAdditionalTax n (if ca then 0 else e)
 | .deathSuccessor d m k estate =>
     if estate then v=.ceasedBeneficiaryLastYear d (m-k) else v=.ceasedSuccessorYearOfDeath d (m-k)
theorem whole_or_direct (ca : Bool) (p : Nat × YoungExit) (v : Deemed) :
 before18 ca p=some v ↔ SpecialExit ca p v := by
 rcases p with ⟨a,x⟩
 cases x <;> simp [before18,SpecialExit] <;> grind

-- California §17509.5(b) references §530A(d)(2), which instead
-- describes basis for §72. Do not infer the additional-tax base.
def separatelySupported (x : Nat × Option Nat) : Option (Nat × Nat) :=
 if x.1≥2026 then x.2.map (fun base => (base,40)) else none
theorem no_charge_by_inference (x : Nat × Option Nat) (v : Nat × Nat) :
 separatelySupported x=some v ↔ x.1>2025 ∧ x.2=some v.1 ∧ v.2=40 := by
 cases h : x.2 <;> simp [separatelySupported,h];grind
end TaxLaw.ProtectedLaw
