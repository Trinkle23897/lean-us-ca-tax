import TaxLaw.BusinessDeductionsOnBothReturns
namespace TaxLaw.ExpenseLaw
open Lean
open TaxCode.Individual (Filing)
open TaxCode.Individual.B (qbiThreshold qbiRange)
open QBI (Item Amount Asset)

def QualifiedItem : Item → Prop
  | .ordinary | .patron1385 | .relatedInterest | .hedge1221 | .businessAnnuity |
     .eblNowDeductible => True
  | .previousLoss y => 2018 ≤ y ∧ y < 2025
  | _ => False

def TaxedInside (p : Amount) := p.connected ∧ p.takenIntoTaxableIncome ∧ QualifiedItem p.kind

theorem included_if_connected (p : Amount) (v : Int) :
   some (QBI.includeAmount p)=some v ↔
    (TaxedInside p ∧ v=p.value) ∨ (¬TaxedInside p ∧ v=0) := by
  have h (t : Item) : QBI.includible t ↔ QualifiedItem t := by
    cases t <;> simp [QualifiedItem,QBI.includible]
  simp [TaxedInside,QBI.includeAmount,←h];grind

structure QualifiedFactors where
  reportedAndAssignable : Bool
  daysAfterExtendedDueDate : Nat
  wages : Nat
  property : Asset
  deriving Repr, ToJson, FromJson

def QualifiedProperty (p : Asset) :=
   p.tangibleDepreciable ∧ p.availableHeldAtClose ∧ p.businessUseThisYear ∧
   p.placed.valid ∧ p.placed.year≤2025 ∧ (20251231≤(ISO.afterMonths p.placed 120).stamp ∨
    2025≤p.lastFull168YearExcludingADS) ∧
   (¬p.boughtWithin60AndDisposedWithin120OfAcquisition ∨
    p.daysUsed≥45 ∨ p.demonstratedOtherPrincipalPurpose)

def theseBases (x : QualifiedFactors) :=
  (QBI.wages x.reportedAndAssignable x.daysAfterExtendedDueDate x.wages, QBI.capital x.property)

theorem limits_apply_independently (x : QualifiedFactors) (v : Nat × Nat) :
   some (theseBases x)=some v ↔
    ((x.reportedAndAssignable ∧ x.daysAfterExtendedDueDate≤60) → v.1=x.wages) ∧
    ((¬x.reportedAndAssignable ∨ x.daysAfterExtendedDueDate>60) → v.1=0) ∧
    (QualifiedProperty x.property → v.2=x.property.unadjustedBasis) ∧
    (¬QualifiedProperty x.property → v.2=0) := by
  cases v
  simp [theseBases,QBI.wages,QBI.capital,QBI.liveAtClose,QBI.rapid,QualifiedProperty];grind

def partAt (s : Filing × Nat × Int) :=
   QBI.taxPart s.1 s.2.1 true s.2.2

theorem service_share_three_ways (x : Filing × Nat × Int) (v : Int) :
   some (partAt x)=some v ↔
   let lower := qbiThreshold x.1
   let span := qbiRange x.1
   let above := (x.2.1:Int) - lower
   (above ≤ 0 ∧ v=x.2.2) ∨
   (0<above ∧ above<span ∧ v=x.2.2*(span-above)/span) ∨ (span≤above ∧ v=0) := by
  have positive : 0 < qbiRange x.1 := by cases x.1 <;> decide
  have delta (a b c : Int) : b - (c-a) = a+b-c := by omega
  simp only [Option.some.injEq,partAt,QBI.taxPart,ite_true,TaxCode.Individual.B.sstbShare,delta]
  grind

def lateWages (days : Nat) := QualifiedFactors.mk true days 58000
       ⟨50000,true,true,true,⟨2025,12,1⟩,2032,true,44,false⟩
end TaxLaw.ExpenseLaw
