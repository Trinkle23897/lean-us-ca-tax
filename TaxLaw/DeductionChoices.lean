import TaxLaw.KinFromNights
import TaxLaw.DeductionPaths
namespace TaxLaw.ParentLaw
open Lean
open Definitions TaxCode.Individual
deriving instance ToJson,FromJson for B.Facts
deriving instance Repr,ToJson,FromJson for DeductionFacts,Deduction,Deductions,Change

def basic (ca : Bool) (f : Filing) :=
  if ca then if California.narrow f then (5706:Int) else 11412
  else B.basicStandard f
def standardAmount (ca : Bool) (x : DeductionFacts) := if ca then caStandard x else usStandard x
def Excluded (ca : Bool) (x : DeductionFacts) : Prop :=
  x.nonresidentAlien ∨ x.shortAccountingChange443a1 ∨ x.estateTrustCommonTrustFundOrPartnership ∨
  x.household.filing = .mfs ∧
    (if ca then x.eitherItemizesCalifornia else x.federal.spouseItemizes || x.federal.electItemize == some true)
def StandardClass (ca : Bool) (x : DeductionFacts) (z : Int) :=
  let extra := if ca then 0 else B.additionalCount x.household x.federal * B.additionalUnit x.household.filing
  let cap := max 1350 (x.household.wages+x.household.seIncome-A.halfSeTax x.household+x.otherEarned+450)
  let amount := basic ca x.household.filing
  Rules.Clauses (¬Excluded ca x) (x.household.canBeClaimedAsDependent ∨ x.spouseDependent)
     0 (amount + extra) (min amount cap + extra) z
theorem standard_amount (ca : Bool) (x : DeductionFacts) (z : Int) :
   some (standardAmount ca x) = some z ↔ StandardClass ca x z := by
  have r (f : Bool) : barred x f = false ↔
    ¬(x.nonresidentAlien ∨ x.shortAccountingChange443a1 ∨
       x.estateTrustCommonTrustFundOrPartnership ∨ x.household.filing = .mfs ∧ f) := by
       rw [← DeductionRules.zero_reason]; cases barred x f <;> simp
  have h : StandardClass ca x (standardAmount ca x) := by
    cases ca
    · simpa only [StandardClass,standardAmount,Excluded,basic,Bool.false_eq_true,↓reduceIte,r] using
        DeductionRules.federal_components x
    · simpa only [StandardClass,standardAmount,Excluded,basic,↓reduceIte,r,Int.add_zero,California.narrow,
          Bool.or_eq_true,beq_iff_eq] using DeductionRules.state_components x
  constructor
  · intro e; rw [←Option.some.inj e]; exact h
  · intro v; exact congrArg some (Rules.determinate _ _ _ _ _ _ _ h v)
def adjustedTaxBase (ca : Bool) (x : Deductions) := if ca then caTaxable x else taxable x
theorem before_zero_floor (ca : Bool) (x : Deductions) (z : Int) :
   some (adjustedTaxBase ca x) = some z ↔
    z = x.gross-x.above - (if !x.individual || x.itemizesByValidElection then (x.itemsAfterLimits:Int)
                           else standardAmount ca x.facts) -
        (if ca then (0:Int) else ((x.remainingAllowed.map fun p => belowAmount p.1 p.2).sum:Int)) := by
  rw [Option.some.injEq,eq_comm]
  cases ca <;> simp [adjustedTaxBase,taxable,caTaxable,standardAmount]
theorem election_changes (x : Change) (b : Bool) :
    some (availableElection x) = some b ↔ (b = true ↔
    (x.postFilingChange = false ∧ x.electionOnReturnAsPrescribed) ∨
    (x.postFilingChange ∧ x.complianceWithRegulations ∧ ¬x.correspondingSpouseTaxCompromised7122 ∧
      (¬x.spouseSeparateCorrespondingYear ∨
       x.consistentSpouseChange ∧ x.bothConsentedInWritingToAttributableAssessmentDespiteLimitations))) := by
  have h := DeductionRules.may_change x
  grind

def standardInput (f : Filing) : DeductionFacts :=
  ⟨{filing:=f,head:={age:=35}},{},false,false,0,false,false,false⟩
def ordinaryItems (f : Filing) (income : Int) : Deductions :=
  ⟨standardInput f,true,false,income,0,0,[]⟩
theorem adult_allowance (ca : Bool) (f : Filing) :
    standardAmount ca (standardInput f) = basic ca f := by
  cases ca <;> cases f <;> decide +kernel
theorem taxable_ordinary (ca : Bool) (f : Filing) (z : Int) :
    adjustedTaxBase ca (ordinaryItems f z) = z - basic ca f := by
  rw [←adult_allowance]
  cases ca <;> simp [ordinaryItems,adjustedTaxBase,caTaxable,taxable,standardAmount]
end TaxLaw.ParentLaw
