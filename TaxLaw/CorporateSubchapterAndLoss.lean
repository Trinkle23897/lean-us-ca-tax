import TaxLaw.SaleOfDonatedProperty
import TaxLaw.PurchasedLosses
import TaxLaw.Incorporation
namespace TaxLaw.AnnualTaxLaw
open Lean
open Incorporation Reorg
deriving instance FromJson for Incorporation.Address
deriving instance Repr,ToJson,FromJson for Reorg.LimitYear

structure CorporatePoint where
  company : Bool
  provision : Incorporation.Address
  amendment13301b3 : Bool
  otherwiseProvided : Option Bool
  applicableDate : Option Nat
  deriving Repr,ToJson,FromJson

def blocked382 (x : CorporatePoint) : Bool :=
  let a := x.provision
  a.number=="382" && (["n"].isPrefixOf a.labels || ["d","3"].isPrefixOf a.labels ||
     (x.amendment13301b3 && ["k","1"].isPrefixOf a.labels))

def corporateChapter (company : Bool) (x : CorporatePoint) : Incorporation.Effect :=
  if x.company != company || !(Reference.branch "C" "").contains x.provision then .outside
  else if blocked382 x then .excludedHere
  else match x.otherwiseProvided with
  | none => .reviewPriority
  | some true => .yields
  | some false => if x.applicableDate=specified 2025 false then .refer 20250101 else .reviewEdition

def Excluded382 (p : CorporatePoint) : Prop :=
  p.provision.number="382" ∧ ∃ tail, p.provision.labels="n"::tail ∨
    p.provision.labels="d"::"3"::tail ∨ (p.amendment13301b3 ∧ p.provision.labels="k"::"1"::tail)

theorem only_three_exclusions (p : CorporatePoint) : blocked382 p ↔ Excluded382 p := by
  simp [blocked382,Excluded382,List.IsPrefix];grind

def InC (company : Bool) (p : CorporatePoint) : Prop :=
   p.company=company ∧ p.provision.path.take 3=["Subtitle A","CHAPTER 1","Subchapter C"]

def EffectInC (company : Bool) (p : CorporatePoint) : Incorporation.Effect → Prop
 | .outside => ¬InC company p
 | .excludedHere => InC company p ∧ Excluded382 p
 | .yields => InC company p ∧ ¬Excluded382 p ∧ p.otherwiseProvided=some true
 | .reviewPriority => InC company p ∧ ¬Excluded382 p ∧ p.otherwiseProvided=none
 | .reviewEdition => InC company p ∧ ¬Excluded382 p ∧ p.otherwiseProvided=some false ∧ p.applicableDate≠some 20250101
 | .refer d => InC company p ∧ ¬Excluded382 p ∧ p.otherwiseProvided=some false ∧ p.applicableDate=some d ∧ d=20250101

theorem exclusions_before_vintage (company : Bool) (p : CorporatePoint) (v : Incorporation.Effect) :
    some (corporateChapter company p)=some v ↔ EffectInC company p v := by
  have a : (Reference.branch "C" "").contains p.provision ↔
    p.provision.path.take 3=["Subtitle A","CHAPTER 1","Subchapter C"] := by
      simp [Reference.contains]
  have b : specified 2025 false=some 20250101 := rfl
  cases v <;> cases h : p.otherwiseProvided <;>
   simp [corporateChapter,EffectInC,InC,←only_three_exclusions,←a,b,h] <;> grind

def percentagesGood (x : LimitYear) :=
  0<x.yearDays && x.daysAfter≤x.yearDays &&
  (x.holders.map Shift.holder).Nodup &&
  (x.holders.map Shift.onTest).sum ≤ 1000000 &&
  x.holders.all (fun h => h.lowInTestPeriod≤h.onTest)

def reducedNOL (ca : Bool) (x : LimitYear) : Option (Option Nat × Nat × Bool) :=
  if percentagesGood x then
    some (if limited ca x then some (allowance x) else none,x.uncoveredBeforeOrOnChange,!ca)
  else none

theorem only_after_control_change (ca : Bool) (x : LimitYear) (v : Option Nat × Nat × Bool) :
    reducedNOL ca x=some v ↔ percentagesGood x ∧ v.2.1=x.uncoveredBeforeOrOnChange ∧ (v.2.2=true ↔ ¬ca) ∧
       Rules.Clauses (x.lossCorporationAndShift ∧ increases x.holders>500000)
           (x.courtReliefApplies ∨ (ca ∧ x.only163jInterest) ∨ (¬ca ∧ x.federalRestructuring382n))
           none (some (allowance x)) none v.1 := by
  rcases v with ⟨n,b,i⟩
  cases ca <;> simp [reducedNOL,limited,Reorg.change,Rules.Clauses] <;> grind

structure Rescue where
  thisChangeUnderRequiredTreasuryPlan : Bool
  intendedWorkforceAndSupplierRationalization : Bool
  /-- Immediately after change. Related and concert groups combined;
      qualifying §501(c)(9) associations excluded. -/
  highestVoteMillionths : Nat
  highestValueMillionths : Nat
  deriving Repr,ToJson,FromJson

def exceptRescue (ca : Bool) (x : Rescue) :=
  !ca && x.thisChangeUnderRequiredTreasuryPlan && x.intendedWorkforceAndSupplierRationalization &&
    max x.highestVoteMillionths x.highestValueMillionths < 500000

theorem inclusive_blocker (ca : Bool) (x : Rescue) (v : Bool) :
    some (exceptRescue ca x)=some v ↔
      (v=true ↔ ¬ca ∧ x.thisChangeUnderRequiredTreasuryPlan ∧ x.intendedWorkforceAndSupplierRationalization ∧
       x.highestVoteMillionths<500000 ∧ x.highestValueMillionths<500000) := by
  cases v <;> simp [exceptRescue] <;> grind

def ownershipShift (units : Nat) : LimitYear :=
  ⟨true,[⟨1,0,300000⟩,⟨2,0,units⟩],1000000,350,0,365,365,0,0,0,false,false,false,true,false⟩
def chapter382 (company tCJA : Bool) : CorporatePoint :=
  ⟨company,⟨"382",["k","1"],["Subtitle A","CHAPTER 1","Subchapter C","PART V"]⟩,tCJA,some false,some 20250101⟩
end TaxLaw.AnnualTaxLaw
