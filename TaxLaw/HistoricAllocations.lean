import TaxLaw.CaliforniaRestoration
namespace TaxLaw.StateCreditLaw
open Lean
open California (Date)
structure FutureProject where
   application : Date
   siteControlAndRegisterDocuments : Bool
   estimatesAndFinancingGapShown : Bool
   plansStartDaysAfterAward : Nat
   attestsIncomplete : Bool
   expenditures : Nat
   housingUnits : Nat
   deriving Repr,ToJson,FromJson

structure RankedProject where
   score : Nat
   inSmallTwentyPercentPool : Bool
   evaluationWindow : Nat × Nat
   announceBy : Nat
   sendFTBAnnualListBy : Nat
   deriving Repr,ToJson,DecidableEq

def scheduleProject (x : FutureProject) : Option RankedProject :=
   let d := x.application
   if !(d.valid && d.stamp≥20270801 && d.stamp<20321201 &&
      (d.month==8 || (d.month==2 && d.day≤28)) &&
      x.siteControlAndRegisterDocuments && x.estimatesAndFinancingGapShown &&
      x.plansStartDaysAfterAward≤180 && x.attestsIncomplete) then none
   else
     let jan := 10000*d.year
     let review := if d.month==8 then (jan+901,jan+930) else (jan+301,jan+331)
     some ⟨x.expenditures+600000*x.housingUnits,x.expenditures<2500000,review,
       if d.month==8 then jan+1015 else jan+415,jan+1201⟩

theorem expenses_plus_units (x : FutureProject) (v : RankedProject) :
   scheduleProject x=some v ↔
    let d := x.application
    let y := d.year*10000
    d.valid ∧ 20270801≤d.stamp ∧ d.stamp<20321201 ∧
    x.siteControlAndRegisterDocuments ∧ x.estimatesAndFinancingGapShown ∧
    x.plansStartDaysAfterAward≤180 ∧ x.attestsIncomplete ∧
    v.score=x.expenditures+x.housingUnits*600000 ∧
    (v.inSmallTwentyPercentPool ↔ x.expenditures<2500000) ∧ v.sendFTBAnnualListBy=y+1201 ∧
    ((d.month=2 ∧ d.day≤28 ∧ v.evaluationWindow=(y+301,y+331) ∧ v.announceBy=y+415) ∨
     (d.month=8 ∧ v.evaluationWindow=(y+901,y+930) ∧ v.announceBy=y+1015)) := by
   cases v; simp [scheduleProject,Nat.mul_comm];grind

/-- Allocation under the partnership agreement. Only the portion of
    disposition loss or deduction attributable to a non-economic share
    goes to the first year following the end of the recapture period. -/
structure PartnerTransfer where
   californiaAgreementCredit : Nat
   economicEffect : Bool
   duringRecapture : Bool
   affectedLossDeduction : Nat
   taxYearSold : Nat
   recaptureEndYear : Nat
   deriving Repr,ToJson,FromJson

def allocateHistoric (x : PartnerTransfer) : Option (Nat × Nat × Nat × Nat) :=
   if x.duringRecapture && x.recaptureEndYear<x.taxYearSold then none
   else if !x.economicEffect && x.duringRecapture then
      some (x.californiaAgreementCredit,0,x.affectedLossDeduction,x.recaptureEndYear+1)
   else some (x.californiaAgreementCredit,x.affectedLossDeduction,0,x.taxYearSold)

theorem agreement_controls_credit (x : PartnerTransfer) (v : Nat × Nat × Nat × Nat) :
   allocateHistoric x=some v ↔
    (x.duringRecapture → x.taxYearSold≤x.recaptureEndYear) ∧ v.1=x.californiaAgreementCredit ∧
     v.2.1+v.2.2.1=x.affectedLossDeduction ∧
     ((x.duringRecapture ∧ ¬x.economicEffect ∧ v.2.1=0 ∧ v.2.2.2=x.recaptureEndYear+1) ∨
      ((¬x.duringRecapture ∨ x.economicEffect) ∧ v.2.2.1=0 ∧ v.2.2.2=x.taxYearSold)) := by
    obtain ⟨a,b,c,d⟩:=v
    simp [allocateHistoric];grind

def applicationWindow (n : Nat) : FutureProject :=
   ⟨⟨2028,2,n⟩,true,true,180,true,2499999,4⟩
end TaxLaw.StateCreditLaw
