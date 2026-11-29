import TaxLaw.CertifiedFacilities
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)

def countMonth (d : Date) := 12*d.year+d.month

/-- Calendar taxpayer. Stop notice gives filing date and
    requested first month off. Both are after election.
    Dollar fraction preserves the exact deduction for this
    month with no independent intra-month rounding. -/
structure FacilityMonth where
  plant : Treatment
  nextTaxYearInstead : Bool
  monthInQuestion : Date
  writtenStop : Option (Date × Date)
  monthEndAmortizableBeforeThisDeduction : Nat
  otherDepreciableBasis : Nat
  deriving Repr, ToJson, FromJson

def FacilityMonth.begins (x : FacilityMonth) :=
   if x.nextTaxYearInstead then 12*(x.plant.finishedOrAcquired.year+1)+1
   else countMonth x.plant.finishedOrAcquired+1

def discontinued (x : FacilityMonth) :=
  x.writtenStop.any (fun t => countMonth t.1 < countMonth t.2 &&
     countMonth t.2≤countMonth x.monthInQuestion)

structure ForMonth where
  allowanceNumerator : Nat
  denominator : Nat
  basisForDepreciation : Nat
  deriving Repr, DecidableEq, ToJson

def FacilityMonth.valid (x : FacilityMonth) (basis : Nat) :=
  x.monthInQuestion.valid && x.monthEndAmortizableBeforeThisDeduction≤basis &&
    x.writtenStop.all (fun t => t.1.valid && t.2.valid)

def inThisMonth (x : FacilityMonth) (p : Nat × Nat) : Option ForMonth :=
 if !x.valid p.2 then none else
 let now := countMonth x.monthInQuestion
 let b := x.monthEndAmortizableBeforeThisDeduction
 if now≥x.begins && now<x.begins+p.1 && !discontinued x then
   some ⟨b,x.begins+p.1-now,x.otherDepreciableBasis⟩
 else some ⟨0,1,x.otherDepreciableBasis+b⟩

def siteDeduction (ca : Bool) (x : FacilityMonth) :=
   (pollution ca x.plant).bind (inThisMonth x)

def DuringElection (x : FacilityMonth) (n : Nat) :=
   x.begins≤countMonth x.monthInQuestion ∧ countMonth x.monthInQuestion<x.begins+n ∧
    ¬∃ t, x.writtenStop=some t ∧ countMonth t.1<countMonth t.2 ∧
        countMonth t.2≤countMonth x.monthInQuestion

def FacilityRule (x : FacilityMonth) (p : Nat × Nat) (v : ForMonth) :=
  x.valid p.2 ∧ v.denominator>0 ∧
   v.allowanceNumerator+v.basisForDepreciation=x.monthEndAmortizableBeforeThisDeduction+x.otherDepreciableBasis ∧
   (DuringElection x p.1 →
       v.denominator+countMonth x.monthInQuestion=x.begins+p.1 ∧
       v.allowanceNumerator=x.monthEndAmortizableBeforeThisDeduction) ∧
   (¬DuringElection x p.1 → v.allowanceNumerator=0 ∧ v.denominator=1)

theorem some_or_all_depreciable (ca : Bool) (x : FacilityMonth) (v : ForMonth) :
   siteDeduction ca x=some v ↔ ∃ p, pollution ca x.plant=some p ∧ FacilityRule x p v := by
  have branch (p : Nat × Nat) : inThisMonth x p=some v ↔ FacilityRule x p v := by
    have stop : discontinued x ↔ ∃ t, x.writtenStop=some t ∧
          countMonth t.1<countMonth t.2 ∧ countMonth t.2≤countMonth x.monthInQuestion := by
      cases h : x.writtenStop <;> simp [discontinued,h]
    obtain ⟨a,b,c⟩ := v
    simp [inThisMonth,FacilityRule,DuringElection,←stop];grind
  simp [siteDeduction,Option.bind_eq_some_iff,branch]

def filedIn (m : Nat) : FacilityMonth :=
   ⟨plantIn true,false,⟨2025,9,30⟩,some (⟨2025,m,1⟩,⟨2025,9,1⟩),40000,42000⟩

theorem notice_before_first_of_month :
   siteDeduction true (filedIn 8)=some ⟨0,1,82000⟩ ∧
   siteDeduction true (filedIn 9)=some ⟨40000,80,42000⟩ := by decide +kernel
end TaxLaw.ExpenseLaw
