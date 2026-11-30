import TaxLaw.OneCaliforniaGroup
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Activity Transaction OtherTax included business receipts taxableElsewhere)
deriving instance Repr,ToJson,FromJson for Transaction,Activity,OtherTax

structure ReceiptsYear where
  year : Nat
  activity : Activity
  realizedOnExchangeServicesOrUseOfPropertyOrCapital : Bool
  allocated25123through25127 : Bool
  grossUnderPriorLaw : Option Nat
  deriving Repr,ToJson,FromJson

structure AmountRealized where
  businessIncome : Bool
  gross : Nat
  sales : Nat
  deriving Repr,ToJson,DecidableEq

def specifiedTransaction : Transaction → Prop
  | .usual => True
  | .capitalContribution dealer | .treasuryIntangible dealer => dealer
  | _ => False

theorem gross_exclusions (t : Transaction) : included t ↔ specifiedTransaction t := by
  cases t <;> simp [included,specifiedTransaction]

instance (t : Transaction) : Decidable (specifiedTransaction t) :=
  decidable_of_iff (included t=true) (gross_exclusions t)

def realized (x : ReceiptsYear) : Option AmountRealized := do
   let r ← if x.year<2011 then x.grossUnderPriorLaw else
             some (if x.realizedOnExchangeServicesOrUseOfPropertyOrCapital then receipts x.activity else 0)
   some ⟨business x.activity,r,if x.allocated25123through25127 then 0 else r⟩

theorem character_and_sales (x : ReceiptsYear) (v : AmountRealized) :
   realized x=some v ↔
   let a := x.activity
   (v.businessIncome ↔ a.regularCourse ∨ a.integralPropertyAcquisitionManagementDisposition) ∧
   (x.year<2011 → x.grossUnderPriorLaw=some v.gross) ∧
   (2011≤x.year → v.gross=(if v.businessIncome ∧ a.recognizedOrWouldBeInUS ∧
         x.realizedOnExchangeServicesOrUseOfPropertyOrCapital ∧ specifiedTransaction a.kind
         then a.cash+a.marketOtherConsideration else 0)) ∧
   v.sales=(if x.allocated25123through25127 then 0 else v.gross) := by
  cases v with
  | mk b g s =>
    by_cases old : x.year<2011
    · cases prior : x.grossUnderPriorLaw <;> simp [realized,old,prior,business] <;> grind
    · simp [realized,old,receipts,business,←gross_exclusions];grind

inductive Region where
  | state | dc | puertoRico | otherPossessionOrTerritory | foreignCountry | itsPoliticalSubdivision | other
  deriving Repr,ToJson,FromJson,DecidableEq

structure Interstate where
  incomeFromBusinessTaxedHere : Bool
  elsewhere : Region
  subjectTo : OtherTax
  jurisdictionOverNet : Bool
  directedOrManagedPrincipallyHere : Bool
  employeePaymentForPersonalServices : Bool
  deriving Repr,ToJson,FromJson

def definitions (x : Interstate) :=
 (x.directedOrManagedPrincipallyHere,x.employeePaymentForPersonalServices,x.elsewhere != .other)

theorem domicile_pay_state (x : Interstate) (v : Bool × Bool × Bool) :
   some (definitions x)=some v ↔ v.1=x.directedOrManagedPrincipallyHere ∧
   v.2.1=x.employeePaymentForPersonalServices ∧ (v.2.2 ↔ x.elsewhere≠.other) := by
  obtain ⟨a,b,c⟩ := v
  simp [definitions];grind

def foreignTaxable (x : Interstate) :=
  (definitions x).2.2 && taxableElsewhere x.subjectTo x.jurisdictionOverNet

def Elsewhere (x : Interstate) :=
   x.elsewhere≠.other ∧ (x.jurisdictionOverNet ∨
        x.subjectTo∈[.netIncome,.franchiseNet,.privilege,.corporateStock])

theorem listed_tax_or_jurisdiction (x : Interstate) (v : Bool) :
    some (foreignTaxable x)=some v ↔ (v ↔ Elsewhere x) := by
  rw [Option.some.injEq,Bool.eq_iff_iff]
  cases h : x.subjectTo <;> simp [foreignTaxable,taxableElsewhere,definitions,Elsewhere,h,iff_comm]

def requiredDivision (x : Interstate) := x.incomeFromBusinessTaxedHere && foreignTaxable x

theorem duty_in_both_states (x : Interstate) (v : Bool) :
   some (requiredDivision x)=some v ↔ (v ↔ x.incomeFromBusinessTaxedHere ∧ Elsewhere x) := by
  have j := (listed_tax_or_jurisdiction x _).mp rfl
  rw [Option.some.injEq,Bool.eq_iff_iff]
  simp [requiredDivision,j,iff_comm]

def treasury (dealer : Bool) : ReceiptsYear :=
  ⟨2025,⟨true,false,true,1000,620,1450,.treasuryIntangible dealer⟩,true,false,none⟩

def market (jurisdiction : Bool) : Interstate := ⟨true,.foreignCountry,.none,jurisdiction,true,false⟩
end TaxLaw.CompanyGroupLaw
