import TaxLaw.CheckCorporateRetailFindings

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- A single design, development, writing, translation, fabrication,
    lease or transfer. Consider both programs and documentation. -/
inductive ProgramOrigin where
  | specialOrder
  | stockOrRepeatedCopy
  | specialModificationSeparate (modificationChargeCents : Nat)
  | specialModificationLumpSumMarketed (previousProgramPriceCents : Nat)
  | specialModificationLumpSumUnmarketed (customServicesSupportedByRecordsCents : Nat)
  deriving Repr, ToJson, FromJson

structure ProgramWork where
  computerAsDefinedIn1502 : Bool
  excludedTapeControlledMachinery : Bool
  systemApplicationPlanOrProgramSubdivision : Bool
  basicOperational995point2 : Bool
  origin : ProgramOrigin
  programChargeCents : Nat
  relatedCustomProgramDocumentationChargeCents : Nat
  deriving Repr, ToJson, FromJson

def validProgramPrice (p : ProgramWork) :=
  match p.origin with
  | .specialModificationSeparate n | .specialModificationLumpSumUnmarketed n =>
      decide (n ≤ p.programChargeCents)
  | _ => true

inductive Portion where
  | entire | none | modifications (cents : Nat)
  deriving DecidableEq, Repr, ToJson

def qualifyProgram (p : ProgramWork) :=
  p.computerAsDefinedIn1502 && !p.excludedTapeControlledMachinery &&
   p.systemApplicationPlanOrProgramSubdivision && !p.basicOperational995point2

def programPortion (p : ProgramWork) : Portion :=
  if !qualifyProgram p then .none else match p.origin with
    | .specialOrder => .entire
    | .stockOrRepeatedCopy => .none
    | .specialModificationSeparate n => .modifications n
    | .specialModificationLumpSumMarketed old =>
        if old*2 ≤ p.programChargeCents then .entire else .none
    | .specialModificationLumpSumUnmarketed services =>
        if services*2 > p.programChargeCents then .entire else .none

def EligibleSoftware (p : ProgramWork) :=
  p.systemApplicationPlanOrProgramSubdivision ∧ p.computerAsDefinedIn1502 ∧
   ¬(p.excludedTapeControlledMachinery ∨ p.basicOperational995point2)

def NewCustom (p : ProgramWork) :=
  p.origin = .specialOrder ∨
   (∃ n, p.origin = .specialModificationLumpSumMarketed n ∧ 100*n ≤ 50*p.programChargeCents) ∨
   (∃ n, p.origin = .specialModificationLumpSumUnmarketed n ∧ 100*n > 50*p.programChargeCents)

def CustomerProgram (p : ProgramWork) : Portion → Prop
  | .entire => EligibleSoftware p ∧ NewCustom p
  | .modifications n => EligibleSoftware p ∧ p.origin = .specialModificationSeparate n
  | .none => ¬EligibleSoftware p ∨ (¬NewCustom p ∧ ¬∃ n, p.origin = .specialModificationSeparate n)

theorem separate_charge_or_new_custom (p : ProgramWork) (s : Portion) :
    programPortion p = s ↔ CustomerProgram p s := by
  have eligible : qualifyProgram p ↔ EligibleSoftware p := by
    simp [qualifyProgram,EligibleSoftware]
    grind
  cases h : p.origin <;> cases s <;> simp [programPortion,CustomerProgram,NewCustom,h,←eligible] <;> grind

structure ProgramTreatment where
  scopeExcludedFromSaleAndPurchase : Portion
  programAmountExcludedCents : Nat
  relatedCustomDocumentationExcludedCents : Nat
  vendorConsumesCustomDocumentation : Bool
  deriving Repr, ToJson, DecidableEq

def programInvoice (x : ProgramWork) : Option ProgramTreatment :=
  if !validProgramPrice x then none else
  let k := programPortion x
  let n := match k with
    | .entire => x.programChargeCents
    | .modifications c => c
    | .none => 0
  some ⟨k,n,if k == .none then 0 else x.relatedCustomProgramDocumentationChargeCents,k != .none⟩

def InScope6010point9 (p : ProgramWork) (v : ProgramTreatment) :=
  validProgramPrice p ∧ CustomerProgram p v.scopeExcludedFromSaleAndPurchase ∧
    match v.scopeExcludedFromSaleAndPurchase with
    | .none => v.programAmountExcludedCents = 0 ∧ v.relatedCustomDocumentationExcludedCents = 0 ∧
        ¬v.vendorConsumesCustomDocumentation
    | .entire => v.programAmountExcludedCents = p.programChargeCents ∧
        v.vendorConsumesCustomDocumentation ∧
        v.relatedCustomDocumentationExcludedCents = p.relatedCustomProgramDocumentationChargeCents
    | .modifications n => v.programAmountExcludedCents = n ∧
        v.vendorConsumesCustomDocumentation ∧
        v.relatedCustomDocumentationExcludedCents = p.relatedCustomProgramDocumentationChargeCents

theorem charges_for_custom_program_only (p : ProgramWork) (v : ProgramTreatment) :
    programInvoice p = some v ↔ InScope6010point9 p v := by
  rcases v with ⟨k,n,a,b⟩
  simp only [programInvoice,InScope6010point9,←separate_charge_or_new_custom]
  cases programPortion p <;> cases k <;> simp <;> grind

def tailored : ProgramWork :=
  ⟨true,false,true,false,.specialModificationLumpSumMarketed 250000,500000,17000⟩

def customProgram := established "Separate charge or substantiated services and program price"
  charges_for_custom_program_only tailored

theorem marketed_and_unmarketed_at_half :
    programInvoice tailored = some ⟨.entire,500000,17000,true⟩ ∧
    programPortion {tailored with origin := .specialModificationLumpSumUnmarketed 250000} = .none ∧
    programPortion {tailored with origin := .specialModificationLumpSumUnmarketed 250001} = .entire ∧
    programPortion {tailored with basicOperational995point2 := true} = .none := by decide +kernel

end TaxLaw.CheckCorporate
