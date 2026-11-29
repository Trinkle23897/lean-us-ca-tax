import TaxLaw.SourcingTrustIncome
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Situs Division)

def statePart (p : Situs) := (TrustIncome.scheduleG p).toOption

def CountedOnce (p : Situs) (v : Division) :=
  ResidentSitus p ∧
  v.stateSourced=p.inState ∧
  ((p.estate ∧ v.additionalForTrustee=0 ∧ v.additionalForInterest=0 ∧
      (p.residentDecedent → v.additionalForEstate=p.outsideState) ∧
      (¬p.residentDecedent → v.additionalForEstate=0)) ∨
   (¬p.estate ∧ v.additionalForEstate=0 ∧
      v.additionalForTrustee=share p.trusteeCounts p.outsideState ∧
      v.additionalForInterest=share p.noncontingentBeneficialInterests
                                   (p.outsideState-v.additionalForTrustee))) ∧
  v.totalHere=v.stateSourced+v.additionalForEstate+v.additionalForTrustee+v.additionalForInterest ∧
  v.totalHere+v.remaining=p.inState+p.outsideState

theorem beneficiaries_take_remainder (p : Situs) (v : Division) :
    statePart p=some v ↔ CountedOnce p v := by
  have yes : TrustIncome.proper p ↔ ResidentSitus p := by
    simp [TrustIncome.proper,TrustIncome.valid,ResidentSitus,and_assoc]
  cases v
  by_cases h : ResidentSitus p
  · have ok := yes.mpr h
    by_cases e : p.estate
    · cases j:p.residentDecedent <;>
        simp [statePart,TrustIncome.scheduleG,CountedOnce,h,ok,e,TrustIncome.taxedHere,j,
              Except.toOption,pure,Except.pure] <;> grind
    · have total := amounts_reconcile p h e
      obtain ⟨_,one,two⟩ := h.2.resolve_left e
      have a := share_bound _ one p.outsideState
      have b := share_bound _ two (p.outsideState-share p.trusteeCounts p.outsideState)
      simp [statePart,TrustIncome.scheduleG,CountedOnce,h,ok,e,total,TrustIncome.taxedHere,
            TrustIncome.first,TrustIncome.second,Except.toOption,pure,Except.pure,share] at *
      grind
  · simp [statePart,TrustIncome.scheduleG,CountedOnce,h,mt yes.mp h]; intro bad; cases bad

/-- §17734 concerns the actual source of each item through the trust.
    Residence apportionment of the trust cannot turn non-CA income
    into CA source income for its nonresident beneficiary. -/
structure K1Item where
  nonresidentWhenIncluded : Bool
  incomeHere : Int
  incomeElsewhere : Int
  deductionHere : Int
  deductionElsewhere : Int
  deriving Repr, ToJson, FromJson

def k1OnState (x : K1Item) : Int × Int :=
  if x.nonresidentWhenIncluded then (x.incomeHere,x.deductionHere)
  else (x.incomeHere+x.incomeElsewhere,x.deductionHere+x.deductionElsewhere)

theorem beneficiary_true_source (x : K1Item) (v : Int × Int) :
    some (k1OnState x) = some v ↔
      (x.nonresidentWhenIncluded ∧ v.1=x.incomeHere ∧ v.2=x.deductionHere) ∨
      (¬x.nonresidentWhenIncluded ∧ v.1-x.incomeHere=x.incomeElsewhere ∧
        v.2-x.deductionHere=x.deductionElsewhere) := by
  cases v
  simp [k1OnState];grind
end TaxLaw.FiduciaryLaw
