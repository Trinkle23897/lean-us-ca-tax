import TaxLaw.ExemptRecognition
import TaxLaw.LocalCaseProof
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (Entity code satisfies notWelfare)

/-! Determine a statutory category before the separate recognition,
    notice, suspension, filing and unrelated income tests. In the
    imported fact type each named determination concerns only its
    category. The numerical code is the §501(c) paragraph or 101
    for §501(d). Codes 102 through 105 denote state classes. -/

def categoryFact (ca : Bool) : Entity → Prop
  | .titleOnly recipient paid transparent => recipient ∧ paid ∧ (transparent → ca)
  | .charity permitted lobbying advocacy equipment sports dedicated =>
      permitted ∧ lobbying ∧ ¬advocacy ∧ (equipment → sports) ∧ (ca → dedicated)
  | .welfare civic dedicated past => civic ∧ (ca → dedicated) ∧ ¬notWelfare past
  | .agriculturalLaborHorticulture cooperative determination => (ca ∧ cooperative) → determination
  | .tradeBody football noninuring => noninuring ∧ ¬(ca ∧ football)
  | .social lawful | .cemetery lawful | .unemploymentTrust lawful | .commonTreasury lawful => lawful
  | .order lodge pays => lodge ∧ pays
  | .veba valid nondiscrimination => valid ∧ nondiscrimination
  | .domesticLodge proper benefits => proper ∧ ¬benefits
  | .localTeachers localOnly sources retirement => localOnly ∧ sources ∧ retirement
  | .employeePension issued approved => issued≤19590624 ∧ approved
  | .post military other total exempt =>
       exempt ∧ 0<total ∧ military+other≤total ∧ 75*total≤100*military ∧
       975*total≤1000*(military+other)
  | .titleTrust owners classes realty transparent =>
       realty ∧ 1≤owners ∧ owners≤35 ∧ classes=1 ∧ (transparent → ca)
  | .selfEmployedPlan qualified otherwiseExempt => ca ∧ qualified ∧ ¬otherwiseExempt
  | .mobile ownerConversion _ => ca ∧ ownerConversion
  | .pool corporations eligible => ca ∧ eligible ∧ 2<corporations
  | .publicFinance financial dedicated => ca ∧ financial ∧ dedicated

instance (s : Bool) (x : Entity) : Decidable (categoryFact s x) := by
    cases x <;> unfold categoryFact <;> infer_instance

theorem by_category (s : Bool) (x : Entity) :
    satisfies s x ↔ categoryFact s x := by
    cases x <;> simp [satisfies,categoryFact,TaxExempt.postQualifies] <;> grind

structure CategoryResult where
   meetsCategoryOnly : Bool
   passthroughLLCReliefUponRecognition : Bool
   entireNetShareIsDividend : Bool
   replacesVEBAReference : Bool
   disregardsExcessContributionSentence : Bool
   deriving Repr,ToJson,DecidableEq

def kindUse (k : Nat) (x : Entity) : Bool :=
   if k=0 then code x≤101 else k==code x

def resultOfKind (k : Nat) (x : Entity) (on : Bool) : CategoryResult :=
   ⟨on,on && k>0 && TaxExempt.llcFeeRelief x,on && code x==101,k==17,k==18⟩

def membershipByClass (k : Nat) (x : Entity) : Option CategoryResult :=
   if !kindUse k x then none else
      some (resultOfKind k x (satisfies (k != 0) x))

theorem exemption_class_only (k : Nat) (x : Entity) (v : CategoryResult) :
    membershipByClass k x=some v ↔
    ((k=0 ∧ code x≤101) ∨ (0<k ∧ code x=k)) ∧
    (v.meetsCategoryOnly ↔ categoryFact (k != 0) x) ∧
    v=resultOfKind k x v.meetsCategoryOnly := by
    have on := by_category (k != 0) x
    have r (b : Bool) : (resultOfKind k x b).meetsCategoryOnly=b := rfl
    simp [membershipByClass,kindUse];grind

def veterans (more : Bool) : Entity := .post 300 (if more then 90 else 89) 400 true
end TaxLaw.EntityIncomeLaw
