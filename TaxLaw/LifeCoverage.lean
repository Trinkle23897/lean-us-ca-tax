import TaxLaw.MaritimeAccounts
import TaxLaw.DeferredCompensation
namespace TaxLaw.ReceiptsLaw
open Lean
open Remuneration
-- Participation tests permit (do not mandate) omission of an
-- employee in one of the §79(d)(3)(B) groups.
structure ParticipationTest where
  years : Nat
  partTimeOrSeasonal : Bool
  inPlan : Bool
  approvedAgreementBargainedBenefits : Bool
  nonresidentAlienWithNoEmployerUSEarnedIncome : Bool
  former : Bool
  separateByRegulation : Bool
  key416Now : Bool
  keyAtDeparture : Bool
  deriving Repr,ToJson,FromJson
def considered79 (p : ParticipationTest) :=
 (p.years < 3 || p.partTimeOrSeasonal || (!p.inPlan && p.approvedAgreementBargainedBenefits) ||
    p.nonresidentAlienWithNoEmployerUSEarnedIncome, p.former && p.separateByRegulation,
    p.key416Now || (p.former && p.keyAtDeparture))
theorem omitted_and_key (p : ParticipationTest) (v : Bool × Bool × Bool) :
 some (considered79 p) = some v ↔
 (v.1 = false ↔ p.years≥3 ∧ ¬p.partTimeOrSeasonal ∧
       (p.inPlan ∨ ¬p.approvedAgreementBargainedBenefits) ∧ ¬p.nonresidentAlienWithNoEmployerUSEarnedIncome) ∧
 (v.2.1 = true ↔ p.former ∧ p.separateByRegulation) ∧
 (v.2.2 = true ↔ p.key416Now ∨ p.former ∧ p.keyAtDeparture) := by
 rcases v with ⟨a,b,c⟩;simp [considered79];grind
structure Church where
  planAndEmployees414eRead501c3 : Bool
  nonreligiousPostsecondary170b1Aii : Bool
  medical170b1AiiiOrSimilar501c3 : Bool
  deriving Repr,ToJson,FromJson
def maintained (p : Church) :=
 p.planAndEmployees414eRead501c3 && !p.nonreligiousPostsecondary170b1Aii && !p.medical170b1AiiiOrSimilar501c3
theorem churches (x : Church) (v : Bool) :
 some (maintained x) = some v ↔
 (v = true ↔ x.planAndEmployees414eRead501c3 ∧ ¬x.nonreligiousPostsecondary170b1Aii ∧
               ¬x.medical170b1AiiiOrSimilar501c3) := by
 simp [maintained];grind
-- For §79(d)(4)-(5), common benefits need not be fixed dollar
-- amounts. A uniform relation to compensation does not disqualify.
def Favored (x : Life) : Prop :=
 let f := x.plan
 x.keyEmployee416 ∧ ¬f.churchExempt ∧
 (¬f.uniformBenefits ∨ ¬f.approvalOr125 ∧ 10*f.participants < 7*f.employees ∧ 20*f.nonKey < 17*f.participants)
theorem key_in_discriminatory (x : Life) : favored x ↔ Favored x := by
 simp [favored,nondiscriminatory,Favored];grind

-- Life aggregates level coverage first. Omit only insurance whose
-- beneficiaries satisfy (b)(2) throughout the covered period.
structure CharityPortion where
 employerDirectOrIndirect : Bool
 soleRecipient170c : Bool
 throughout : Bool
 portion : Nat
 deriving Repr,ToJson,FromJson
def notCounted (p : CharityPortion) :=
 if p.throughout && (p.soleRecipient170c || p.employerDirectOrIndirect) then p.portion else 0
theorem remove_beneficiary (p : CharityPortion) (v : Nat) :
 some (notCounted p) = some v ↔
 (if p.throughout ∧ (p.employerDirectOrIndirect ∨ p.soleRecipient170c) then v=p.portion else v=0) := by
 simp [notCounted];grind

def imputed (x : Life) : Option Nat :=
 if x.plan.nonKey > x.plan.participants || x.plan.participants > x.plan.employees || x.fullMonths > 12
 then none else some (insurance x)
-- 1/10 cent. Rate per $1,000 applied to nearest $100 of excess,
-- actual cost compared in the same units before employee payments.
def TermCost (x : Life) (n : Nat) : Prop :=
 x.plan.nonKey ≤ x.plan.participants ∧ x.plan.participants ≤ x.plan.employees ∧ x.fullMonths ≤ 12 ∧
 (if x.terminatedAndDisabled ∨ (x.under72m3 ∧ ¬x.paidFrom420e4) then n=0 else
   let table := fun dollars : Nat => ((dollars+50)/100)*rate x.age*x.fullMonths
   (Favored x → n=max (table x.coverage) (10*x.actualCostCents)-10*x.afterTaxEmployeeCents) ∧
   (¬Favored x → n=table (x.coverage-50000)-10*x.afterTaxEmployeeCents))
theorem level_term (x : Life) (v : Nat) : imputed x = some v ↔ TermCost x v := by
 have k := key_in_discriminatory x
 cases e : favored x <;> simp [imputed,insurance,inScope,costTenths,TermCost,e] <;> grind
def policy79 (nonKey : Nat) : Life :=
 ⟨⟨200,100,nonKey,false,true,false⟩,true,53,60000,12,false,false,false,23000,0⟩
end TaxLaw.ReceiptsLaw
