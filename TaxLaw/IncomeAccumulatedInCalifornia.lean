import TaxLaw.ExemptTrustBusiness
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Arrears Reason)

/-- One income lot, including capital added to corpus. For
    §17745(a) the tax must be unpaid when due and, if payable
    earlier, still unpaid when this lot is distributable. -/
inductive LiabilityHistory where
  | trustTaxByResidence (missedDueDate distributableBeforeDue unpaidAtDistributable : Bool)
  | unpaidBecauseInterestContingent
  | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Accrued where
  history : LiabilityHistory
  caIncome : Nat
  otherIncome : Nat
  yearsAccumulatedBeforeCurrent : Nat
  addedToPrincipal : Bool
  distributable : Bool
  hasDistributed : Bool
  resident : Bool
  residentDuringAccumulation : Bool
  leftAndReturnedWithinStatutoryMonths : Bool
  contraryResidenceEstablished : Bool
  deriving Repr, FromJson, ToJson

def normalResident (x : Accrued) :=
  x.resident || (x.residentDuringAccumulation && x.leftAndReturnedWithinStatutoryMonths &&
                    !x.contraryResidenceEstablished)

def reasons (x : Accrued) : Reason :=
  match x.history with
  | .trustTaxByResidence due early stillOwed =>
    if x.distributable && due && (early || stillOwed) then .unpaidResidenceTax else .ordinary
  | .unpaidBecauseInterestContingent =>
    if x.distributable || x.hasDistributed then .contingentUntaxed else .ordinary
  | .other => .ordinary

def arrearFacts (x : Accrued) : Arrears :=
  ⟨reasons x,x.caIncome+(if normalResident x then x.otherIncome else 0),
    x.resident,x.residentDuringAccumulation,x.leftAndReturnedWithinStatutoryMonths,
    x.contraryResidenceEstablished,x.yearsAccumulatedBeforeCurrent⟩

structure Recognition where
  amount : Nat
  years : Nat
  precludes665through668 : Bool
  deriving DecidableEq, Repr, ToJson

def assessArrear (x : Accrued) : Option Recognition :=
  let f := arrearFacts x
  (TrustIncome.localAmount f).map fun v => ⟨v.1,v.2,TrustIncome.contingent f⟩

def SubdivisionB (x : Accrued) :=
  x.history = .unpaidBecauseInterestContingent ∧ (x.hasDistributed ∨ x.distributable) ∧ normalResident x

def SubdivisionA (x : Accrued) :=
  x.distributable ∧ ∃ early stillOwed, x.history = .trustTaxByResidence true early stillOwed ∧
      (early ∨ stillOwed)

def AllocatedState (x : Accrued) (v : Recognition) :=
  (SubdivisionB x ∧ v.amount=x.caIncome+x.otherIncome ∧
     v.years=min 6 (1+x.yearsAccumulatedBeforeCurrent) ∧ v.precludes665through668) ∨
  (SubdivisionA x ∧ v.years=1 ∧ ¬v.precludes665through668 ∧
     (normalResident x → v.amount=x.caIncome+x.otherIncome) ∧
     (¬normalResident x → v.amount=x.caIncome))

theorem state_instead_of_throwback (x : Accrued) (v : Recognition) :
    assessArrear x=some v ↔ AllocatedState x v := by
  unfold AllocatedState
  have a : (arrearFacts x).reason = .unpaidResidenceTax ↔ SubdivisionA x := by
    cases k : x.history <;> simp [SubdivisionA,arrearFacts,reasons,k] <;> grind
  have b : TrustIncome.contingent (arrearFacts x) ↔ SubdivisionB x := by
    cases k : x.history <;>
      simp [SubdivisionB,TrustIncome.contingent,TrustIncome.presumedHere,arrearFacts,reasons,normalResident,k] <;> grind
  have exclusive : SubdivisionB x → normalResident x ∧ ¬SubdivisionA x := by
    simp [SubdivisionA,SubdivisionB];grind
  cases v
  simp only [assessArrear,TrustIncome.localAmount,TrustIncome.priorYears]
  by_cases c : TrustIncome.contingent (arrearFacts x)
  · have h := exclusive (b.mp c)
    simp [c,b.mp c,h.2]
    simp [arrearFacts,h.1];grind
  · by_cases d : (arrearFacts x).reason = .unpaidResidenceTax
    · simp [c,d,a.mp d,mt b.mpr c];simp [arrearFacts];grind
    · simp [c,d,mt a.mpr d,mt b.mpr c]

theorem income_despite_capitalization (x : Accrued) :
    assessArrear {x with addedToPrincipal:=true}=assessArrear x := rfl

def accumulated (rebut : Bool) : Accrued :=
  ⟨.unpaidBecauseInterestContingent,40000,80000,7,true,true,true,false,true,true,rebut⟩
end TaxLaw.FiduciaryLaw
