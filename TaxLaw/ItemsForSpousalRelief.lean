import TaxLaw.ParagraphJudgments
import TaxLaw.SpousalRelief
import TaxLaw.AccuracyBasis
import TaxLaw.BusinessDays
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (Asset LiabilityShare)

-- One established portion of a deficiency at a time. For ordinary items use
-- nonnegative net adjustments. A separately assigned credit or other tax
-- carries the *deficiency* it produced. Split directly assigned amounts into
-- individual portions. The §(d)(1) numerator and denominator exclude them.
inductive AdjustmentBasis where
 | ordinary
 | separateStatusAloneDisallowsWholeDeductionOrCredit
 | socialSecurity86
 | childLiabilityIncludedOnReturn
 deriving DecidableEq, Repr, ToJson, FromJson

inductive AdjustmentKind where
 | income
 | disallowedCredit
 | taxOnReturn (imposingSection : Nat)
 deriving DecidableEq, Repr, ToJson, FromJson

def directAdjustment (ca : Bool) : AdjustmentKind → Bool
 | .income => false
 | .disallowedCredit => true
 | .taxOnReturn n => if ca then n != 17041 && n != 17062 else n != 1 && n != 55

structure ApportionItem where
  kind : AdjustmentKind
  basis : AdjustmentBasis
  totalCents : Nat
  mineOnSeparateBasis : Nat
  shiftBenefitToOther : Nat
  shiftBenefitToMe : Nat
  properJointOrChildAllocation : Option Nat
  agencyAssignedOnProofOfFraud : Option Nat
  deriving Repr, ToJson, FromJson

def jointRecomputation (ca : Bool) (i : ApportionItem) :=
  i.basis == .separateStatusAloneDisallowsWholeDeductionOrCredit ||
   (!ca && i.basis == .socialSecurity86)

def applicantAllocation (ca : Bool) (i : ApportionItem) : Option Nat := do
   let value ← if jointRecomputation ca i || i.basis == .childLiabilityIncludedOnReturn then
                  i.properJointOrChildAllocation
               else if i.agencyAssignedOnProofOfFraud.isSome then i.agencyAssignedOnProofOfFraud
               else if i.mineOnSeparateBasis ≤ i.totalCents && i.shiftBenefitToOther ≤ i.mineOnSeparateBasis &&
                  i.shiftBenefitToMe ≤ i.totalCents-i.mineOnSeparateBasis then
                  some (i.mineOnSeparateBasis-i.shiftBenefitToOther+i.shiftBenefitToMe)
               else none
   if value>i.totalCents || (directAdjustment ca i.kind && value != 0 && value != i.totalCents)
   then none else some value

def allocateOne (ca : Bool) (s : LiabilityShare) (i : ApportionItem) : LiabilityShare :=
   match applicantAllocation ca i with
   | none => {s with allocatedAfterBenefitAndChildRules:=false}
   | some v =>
     if directAdjustment ca i.kind then
       {s with mySpecificTaxesAndDisallowedCredits:=s.mySpecificTaxesAndDisallowedCredits+v}
     else {s with netItemsMine:=s.netItemsMine+v,netItemsBoth:=s.netItemsBoth+i.totalCents}

theorem credits_outside_ratio (ca : Bool) (s : LiabilityShare) (i : ApportionItem)
    (h : directAdjustment ca i.kind) :
    (allocateOne ca s i).netItemsMine=s.netItemsMine ∧
    (allocateOne ca s i).netItemsBoth=s.netItemsBoth := by
  cases t : applicantAllocation ca i <;> simp [allocateOne,t,h]

def applicantShare (ca : Bool) (netDeficiency : Nat) (proved : Bool)
    (items : List ApportionItem) : LiabilityShare :=
  items.foldl (allocateOne ca) ⟨netDeficiency,0,0,0,proved⟩

structure AssetReceived where
  dateTransferred : Date
  propertyOrRightFromJointFiler : Bool
  pursuantToDecreeOrIncidentWriting : Bool
  avoidancePrincipalPurposeFinding : Option Bool
  valueCents : Nat
  deriving Repr, ToJson, FromJson

-- First CA proposed assessment / first federal letter allowing Appeals review.
def presumedRecent (first : Option Date) (s : AssetReceived) :=
  first.any (fun d => decide ((Procedure.months {d with year:=d.year-1} 0).stamp < s.dateTransferred.stamp))

def receivedAsset (letter : Option Date) (s : AssetReceived) : Asset :=
  ⟨s.propertyOrRightFromJointFiler,presumedRecent letter s,s.pursuantToDecreeOrIncidentWriting,
    s.avoidancePrincipalPurposeFinding,s.valueCents⟩

theorem decree_only_removes_presumption (letter : Option Date) (s : AssetReceived)
   (h : s.pursuantToDecreeOrIncidentWriting) :
   Returns.disqualified (receivedAsset letter s) ↔
      s.propertyOrRightFromJointFiler ∧ s.avoidancePrincipalPurposeFinding=some true := by
  cases k : s.avoidancePrincipalPurposeFinding <;> simp [receivedAsset,Returns.disqualified,h,k]

def splitExpenses : List ApportionItem :=
  [⟨.income,.ordinary,1000000,400000,100000,0,none,none⟩,
   ⟨.disallowedCredit,.ordinary,50000,50000,0,0,none,none⟩]

def transferOn (day : Nat) : AssetReceived := ⟨⟨2025,8,day⟩,true,false,none,45000⟩
theorem important_single_day :
   let letter := some (Date.mk 2026 8 10)
   Returns.disqualified (receivedAsset letter (transferOn 10))=false ∧
   Returns.disqualified (receivedAsset letter (transferOn 11))=true ∧
   Returns.portion (applicantShare false 200000 true splitExpenses)=some (110000000000,1000000) :=
     by decide +kernel
end TaxLaw.CodeConstructionLaw
