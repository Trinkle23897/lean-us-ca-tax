import TaxLaw.ForeignIncomeBase
namespace TaxLaw.EnterpriseLaw
open Lean
structure ForeignFirm where
  base : Income882
  benefits : Benefits
  noOfficeOrPlaceHere : Bool
  hasUSAgent : Bool
  mustFile6012 : Bool
  deriving Repr,ToJson,FromJson
structure RegularBase where
   deductionsAvailableAgainstConnected : Nat
   taxable : Nat
   regularBeforeCreditsCents : Nat
   deriving Repr,ToJson,DecidableEq
structure Overseas where
   incomes : Split
   ordinary : Option RegularBase
   creditsPassing882cOnly : Nat
   returnBarAlsoAppliesTo541 : Bool
   agentMustFile : Bool
   deriving Repr,ToJson,DecidableEq
def regular882 (x : ForeignFirm) (g : Nat) : RegularBase :=
    let base := g-deductions x.benefits
    ⟨deductions x.benefits,base,21*base⟩
def overseas (x : ForeignFirm) : Overseas :=
   let s := partition x.base
   ⟨s,s.grossFor11Or55Or59A.map (regular882 x),usable x.benefits,false,
      x.noOfficeOrPlaceHere && x.hasUSAgent && x.mustFile6012⟩
def Rights (x : ForeignFirm) (o : Overseas) :=
   let b := x.benefits
   let entitled := b.trueAccurateFiledAsRequiredWithAllInformation
   PartitionRule x.base o.incomes ∧ ¬o.returnBarAlsoAppliesTo541 ∧
   (o.agentMustFile ↔ x.hasUSAgent ∧ x.mustFile6012 ∧ x.noOfficeOrPlaceHere) ∧
   o.creditsPassing882cOnly = b.allowable33+b.allowable34+(if entitled then b.otherAllowedCredits+b.allowableUnder906 else 0) ∧
    match o.incomes.grossFor11Or55Or59A,o.ordinary with
     | none,none => True
     | some g,some q =>
       q.deductionsAvailableAgainstConnected =
         (if entitled then b.allowableUnderRegulationsConnectedDeductions+b.allowable170RegardlessOfConnection else 0) ∧
       q.taxable+min g q.deductionsAvailableAgainstConnected = g ∧ q.regularBeforeCreditsCents = q.taxable*21
     | _,_ => False
theorem rights_of_foreign_firm (x : ForeignFirm) (o : Overseas) :
    overseas x = o ↔ Rights x o := by
   obtain ⟨s,t,c,h,b⟩ := o
   simp only [overseas,Rights,←federal_base,Overseas.mk.injEq]
   by_cases p : partition x.base = s
   · simp only [p,true_and]
     cases t with
     | none => cases s.grossFor11Or55Or59A <;> simp [usable];grind
     | some r =>
       cases r; cases s.grossFor11Or55Or59A <;> simp [regular882,usable,deductions];grind
   · simp [p]
def section882 (x : ForeignFirm) : Option (Option Overseas) :=
    if !x.base.foreignCorporation then some none
    else if resolvedIncome x.base then some (some (overseas x)) else none
def ForeignLiability (x : ForeignFirm) (v : Option Overseas) :=
    (¬x.base.foreignCorporation ∧ v = none) ∨ (x.base.foreignCorporation ∧ resolvedIncome x.base ∧
      ∃ o, Rights x o ∧ v = some o)
theorem return_of_foreign_firm (x : ForeignFirm) (v : Option Overseas) :
    section882 x = some v ↔ ForeignLiability x v := by
   simp [ForeignLiability,section882,←rights_of_foreign_firm];grind
theorem domestic_rate_on_connected_only (x : ForeignFirm) (o : Overseas) (base : RegularBase)
  (f : section882 x = some (some o)) (b : o.ordinary = some base) :
    Imposition.corporate ⟨⟨.ordinary,false⟩,base.taxable⟩ = .subjectTo882 ∧
    base.regularBeforeCreditsCents = 21*base.taxable ∧ o.incomes.grossFor11Or55Or59A.isSome := by
  have h := (return_of_foreign_firm x _).mp f
  simp [ForeignLiability,←rights_of_foreign_firm] at h
  constructor
  · rfl
  simp only [overseas] at h
  obtain ⟨_,_,rfl⟩ := h
  cases d : (partition x.base).grossFor11Or55Or59A <;> simp [d,regular882] at *;grind
end TaxLaw.EnterpriseLaw
