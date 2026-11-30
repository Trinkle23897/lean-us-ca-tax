import TaxLaw.MultipleParachutePayments

namespace TaxLaw.CorporateEarningsLaw
open California (Date)

def contingentBonus (amount : Nat) : ChangeAward :=
  {id := 1,received := ⟨2025,6,30⟩,amountOrVestedFairValue := amount,
   contract := {made := ⟨2023,9,26⟩,preChange := true,requiresActualChange := true},asWages3401 := true}
def twoBonuses (later : Nat) : ParachutePackage :=
  let other := {contingentBonus later with id := 2,received := ⟨2025,12,30⟩}
  ⟨saleToOutside 51,twoEquityClasses,employeeStatus 101,recentFivePeriods 100000,[contingentBonus 200000,other],true⟩
def compensationAfterSale (n : Nat) := (parachuteAccount (twoBonuses n)).map fun c =>
  (c.cliffReached,(c.rows.map (·.assignedBase)).sum,totalExcess280G c,exciseOnCalendar 2025 c)
set_option maxRecDepth 90000 in
theorem discounted_cliff_and_nominal_excess :
    compensationAfterSale 102374 = some (false,0,0,0,0) ∧
    compensationAfterSale 102375 = some (true,100000,202375,4047500,4047500) :=
  by constructor <;> decide +kernel

-- Reg. §1.280G-1 Q/A-37(e), examples 1 and 2.
def alternativeViolation (ordinary : Nat) : ParachutePackage :=
  let second := {contingentBonus 150000 with id := 2,violation := some ⟨true,true,true⟩}
  {twoBonuses 0 with awards := [contingentBonus ordinary,second]}
def largerOfBothTreatments (n : Nat) :=
  (parachuteAccount (alternativeViolation n)).map fun a =>
    (a.rows.map (·.asSecuritiesViolation),totalExcess280G a)
theorem securities_treatment_uses_greater_aggregate :
    largerOfBothTreatments 100000 = some ([false,true],50000) ∧
    largerOfBothTreatments 200000 = some ([false,false],250000) :=
  by decide +kernel

def amendmentBonus (rebutted : Bool) : ParachutePackage :=
  let agreement : ChangeContract :=
    {made := ⟨2022,1,1⟩,preChange := true,amendment := some ⟨⟨2025,2,1⟩,100000⟩,
     presumptionRebuttedByClearEvidence := rebutted}
  let award := {contingentBonus 500000 with
    contract := agreement,eligibleFutureServicesProved := 100000,eligiblePastServicesProved := 125000}
  {twoBonuses 0 with awards := [award]}
theorem amendment_presumes_only_increment :
    let use := fun b => (parachuteAccount (amendmentBonus b)).map fun a =>
      ((a.rows.map (·.payment.presumed)).sum,a.contingentPresent,totalExcess280G a)
    use false = some (400000,300000,175000) ∧ use true = some (0,0,0) := by decide +kernel

def accelerationOfVestedPay (recent : Bool) : ParachutePackage :=
  let d : Date := if recent then ⟨2025,1,1⟩ else ⟨2023,1,1⟩
  let award := {contingentBonus 102375 with
    id := 2,contract := {made := d,preChange := true},
    acceleration := .faster ⟨2025,12,30⟩ 102375 none {}}
  {twoBonuses 0 with awards := [contingentBonus 297625,award]}
theorem only_time_value_unless_presumed :
    let tax := fun b => (parachuteAccount (accelerationOfVestedPay b)).map (fun a =>
      (a.contingentPresent,totalExcess280G a,exciseOnCalendar 2025 a))
    tax false = some (300000,200000,4000000,4000000) ∧
    tax true = some (400000,300000,6000000,6000000) := by decide +kernel

def lateControlChange (prepay : Bool) : ParachutePackage :=
  let day : Date := ⟨2025,12,15⟩
  let a := {contingentBonus 200000 with received := day}
  let b := {contingentBonus 102180 with id := 2,received := ⟨2026,6,15⟩,prepayExciseOnChange := prepay}
  {twoBonuses 0 with change := {saleToOutside 51 with day},awards := [a,b]}
def delayedExcise (early : Bool) :=
  (parachuteAccount (lateControlChange early)).map fun a =>
    (roundDollars (deductionDeniedIn 2025 a),(exciseOnCalendar 2025 a).1,(exciseOnCalendar 2026 a).1)
theorem prepayment_discounts_only_future_excise :
    delayedExcise false = some (133333,2666667,1376933) ∧
    delayedExcise true = some (133333,4014224,0) := by decide +kernel

def uncertainBonus (bp : Nat) : ParachutePackage :=
  let s := lateControlChange false
  {s with awards := s.awards.map (fun (a : ChangeAward) => if a.id == 2 then {a with expectedPaymentBP := bp} else a)}
theorem future_risk_reprices_first_payment :
    let tax := fun bp => (parachuteAccount (uncertainBonus bp)).map (exciseOnCalendar 2025)
    tax 4999 = some (0,0) ∧ tax 5000 = some (2666667,2666667) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
