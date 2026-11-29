import TaxLaw.MilestonesAndLabor
import TaxLaw.HistoricCredit
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives
deriving instance Repr,ToJson,FromJson for Assets,EndUse,Cessation

theorem investment_sum (x : Assets) (v : Nat) :
     some (investmentTotal x)=some v ↔
     v=[x.rehabilitation,x.energy,x.coal,x.gasification,x.advancedEnergy,
         x.advancedManufacture,x.cleanElectric].sum := by
   simp [investmentTotal];omega

/-- Ordinary post-transition owner, previously placed in service,
    federal QRE after exclusions, no progress allowance or bonus
    depreciation. Dollar QRE yields exact cents at both rates. -/
structure RehabilitationYear where
   history : Preservation
   currentYear : Nat
   deriving Repr,ToJson,FromJson

def HistoricBuilding (p : Preservation) : Prop :=
   ¬p.residenceOnly ∧ p.priorUseCertifiedDepreciableFederalNoSpecialCase ∧
   (p.months=24 ∨ (p.months=60 ∧ p.phasedPreStartPlan)) ∧
   p.inSelectedWindow>5000 ∧ p.inSelectedWindow>p.measuringAdjustedBasis

def rehabAnnual (x : RehabilitationYear) : Nat × Nat :=
   let p := x.history
   if !federalHistoric p || x.currentYear<p.placed || x.currentYear>p.placed+4 then (0,0)
   else (4*p.includedQualifiedExpense,if x.currentYear=p.placed then 20*p.includedQualifiedExpense else 0)

theorem share_and_basis (x : RehabilitationYear) (v : Nat × Nat) :
    some (rehabAnnual x)=some v ↔
      let p := x.history
      Rules.Clauses (HistoricBuilding p)
        (x.currentYear<p.placed ∨ p.placed+5≤x.currentYear) (0,0)
        (4*p.includedQualifiedExpense,if p.placed=x.currentYear then 20*p.includedQualifiedExpense else 0)
        (0,0) v := by
   have h : federalHistoric x.history ↔ HistoricBuilding x.history := by
      simp [federalHistoric,HistoricBuilding,substantial];grind
   simp [rehabAnnual,Rules.Clauses,←h];grind

theorem five_shares (p : Preservation) (h : federalHistoric p) :
   5*(rehabAnnual ⟨p,p.placed⟩).1=(rehabAnnual ⟨p,p.placed⟩).2 := by
    simp [rehabAnnual,h,show ¬p.placed+4<p.placed by omega];omega

def retainProperty : EndUse → Prop
  | .deathTransfer | .section381 => True
  | .mereForm retains interest => retains ∧ interest
  | .other => False

def generalRecapture (x : Cessation) : Option (Nat × Nat × Nat) :=
   if !x.ordinaryDispositionOnly then none
   else if noRecapture x then some (0,0,0) else some (ordinaryRecapture x)

theorem termination_and_basis (x : Cessation) (v : Nat × Nat × Nat) :
    generalRecapture x=some v ↔ x.ordinaryDispositionOnly ∧
      (((retainProperty x.event ∨ 5≤x.fullYears) ∧ v=(0,0,0)) ∨
       (¬retainProperty x.event ∧ x.fullYears<5 ∧
         v.1=((5-x.fullYears)*x.lostAllowedBeforePercent+2)/5 ∧
         v.2.1=x.section39Adjustment ∧
         v.2.2=(if x.energyOrCleanElectricOnly then (v.1+v.2.1+1)/2 else v.1+v.2.1))) := by
   have h : preserved x.event ↔ retainProperty x.event := by
     cases x.event <;> simp [preserved,retainProperty]
   obtain ⟨a,b,c⟩:=v
   simp [generalRecapture,ordinaryRecapture,noRecapture,basisPart,rateRemaining,DRD.ratio,←h];grind

/-- 26 CFR 1.47-7(e)(3), single sale after full prior credits.
    Prior installments and anniversaries are measured separately.
    Cents are multiplied by five so the calculations remain exact. -/
structure SaleOfBuilding where
   disposition : EndUse
   annualCents : Nat
   anniversaries : Nat
   yearsClaimed : Nat
   deriving Repr,ToJson,FromJson

def lossFifths (x : SaleOfBuilding) :=
   if preserved x.disposition then 0 else rateRemaining x.anniversaries

def historicExit (x : SaleOfBuilding) : Option (Nat × Nat × Nat) :=
   if x.yearsClaimed>5 then none
   else some (x.annualCents*x.yearsClaimed*lossFifths x,
              (5-lossFifths x)*x.annualCents,5-x.yearsClaimed)

theorem past_and_future (x : SaleOfBuilding) (v : Nat × Nat × Nat) :
    historicExit x=some v ↔
     v.2.2+x.yearsClaimed=5 ∧ v.1=x.annualCents*x.yearsClaimed*lossFifths x ∧
     v.2.1+x.annualCents*lossFifths x=5*x.annualCents := by
   have cap : lossFifths x≤5 := by unfold lossFifths rateRemaining;split <;> omega
   have balance : (5-lossFifths x)*x.annualCents+x.annualCents*lossFifths x=5*x.annualCents := by
      rw [Nat.mul_comm x.annualCents,←Nat.add_mul,Nat.sub_add_cancel cap]
   obtain ⟨p,a,t⟩:=v
   simp [historicExit];grind

theorem treasury_example_three :
    historicExit ⟨.other,800000,2,2⟩=some (960000*5,320000*5,3) := by decide +kernel
end TaxLaw.StateCreditLaw
