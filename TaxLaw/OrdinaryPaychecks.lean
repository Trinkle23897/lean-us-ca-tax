import TaxLaw.PeriodicWageWithholding
import TaxLaw.WithheldAnnualCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean

/-- Amounts are cents. W-2 equivalents separate boxes 1, 3, 5 and
    California PIT/SDI amounts after classifying wages, exclusions,
    deferrals and totalization agreements. Box 6 includes both taxes. -/
structure PayrollCash where
  federalIncome : Nat := 0
  stateIncome : Nat := 0
  social : Nat := 0
  medicare : Nat := 0
  disability : Nat := 0
  deriving DecidableEq, Repr, ToJson, FromJson

def combineCash (a b : PayrollCash) : PayrollCash :=
  ⟨a.federalIncome+b.federalIncome,a.stateIncome+b.stateIncome,a.social+b.social,
   a.medicare+b.medicare,a.disability+b.disability⟩

def withheldTotal (t : PayrollCash) :=
  t.federalIncome+t.stateIncome+t.social+t.medicare+t.disability

structure SupplementalWages where
  us : Nat := 0
  ca : Nat := 0
  separatelyStated : Bool := false
  flatUS : Bool := false
  flatCA : Bool := false
  stockOptionOrBonus : Bool := false
  allAtTopOnCrossing : Bool := false
  section83i : Bool := false
  deriving Repr, ToJson, FromJson

/-- Amounts beyond the cap are already on the mandatory flat method.
    An employer may apply it to the entire crossing payment. -/
def supplementalBelowMillion (prior : Nat) (s : SupplementalWages) :=
  if s.section83i || (s.allAtTopOnCrossing && prior+s.us > 100000000) then 0
  else min s.us (100000000-prior)

def regularUSTaxCents (s : PayrollCash) :=
  payrollPercent (min 17610000 s.social) 620 + payrollPercent s.medicare 145

def personalMedicareWithholding (hiCents : Nat) := payrollPercent (hiCents-20000000) 90

theorem same_medical_collection (pay : Nat) :
    personalMedicareWithholding (100*pay) = Wages.cumulativeWithholding pay := by
  unfold personalMedicareWithholding payrollPercent nearestPay Wages.cumulativeWithholding
  omega

def cumulativeTaxWages (s : PayrollCash) : PayrollCash :=
  {social := payrollPercent (min 17610000 s.social) 620,
   medicare := payrollPercent s.medicare 145 + personalMedicareWithholding s.medicare,
   disability := payrollPercent s.disability 120}

/-- A separate supplemental payment. Federal inputs combine the
    current or preceding regular pay with earlier supplements in
    the same period. DE 44 uses the current regular pay. Amounts
    withheld include any voluntary increase on the regular payment. -/
structure RelatedPeriodPay where
  federalBase : Nat
  federalAlreadyWithheld : Nat
  californiaBase : Nat
  californiaAlreadyWithheld : Nat
  deriving Repr, ToJson, FromJson

structure WagePayment where
  paidOn : California.Date
  period : PayPeriod
  w4 : WageW4 := {}
  de4 : WageDE4 := {}
  method : PayrollMethod := .ordinary
  /-- Income columns exclude the separate supplement and amounts
      reported without regular withholding. Payroll bases include them. -/
  wages : PayrollCash
  supplemental : SupplementalWages := {}
  usReportOnly : Nat := 0
  caReportOnly : Nat := 0
  cashAfterOtherRequiredCharges : Nat
  /-- Entries override expected withholding when a payroll or W-2
      shows actual withholding. Reconcile corrections before entering. -/
  actual : Option PayrollCash := none
  relatedRegularPay : Option RelatedPeriodPay := none
  deriving Repr, ToJson, FromJson

def taxablePaycheck (q : WagePayment) : PayrollCash :=
  {q.wages with
   federalIncome := q.wages.federalIncome+q.supplemental.us+q.usReportOnly,
   stateIncome := q.wages.stateIncome+q.supplemental.ca+q.caReportOnly}

structure EarlierPay where
  wages : PayrollCash := {}
  combinedSupplementalUS : Nat := 0
  regularWithheldThisOrLastYear : Bool := false
  deriving Repr, ToJson, FromJson

structure PaycheckResult where
  wages : PayrollCash
  required : PayrollCash
  employeeWithheld : PayrollCash
  usVoluntary : Nat
  caVoluntary : Nat
  employerFica : Nat
  regularWithheldUS : Bool
  deriving DecidableEq, Repr, ToJson

def payUnderCertificate (q : WagePayment) (low : Nat) :=
  let current := q.wages.federalIncome + if q.supplemental.flatUS then 0 else low
  if current == 0 then 0 else current+(q.relatedRegularPay.map (·.federalBase)).getD 0

/-- Regular, concurrent or separate payments under IRS Pub. 15,
    §7, and California DE 44. Tax at the mandatory top rate
    is computed outside the aggregate. -/
def paycheck (before : EarlierPay) (q : WagePayment) : Option PaycheckResult := do
  let g := q.wages
  let w := q.w4
  let s := q.supplemental
  let low := supplementalBelowMillion before.combinedSupplementalUS s
  let covered := taxablePaycheck q
  guard (q.paidOn.valid && q.paidOn.year == 2025 && coherentW4 w && g.social ≤ g.medicare)
  let standard ← periodUS q.period w q.method g.federalIncome
  let separate := q.relatedRegularPay.isSome
  let regular := q.relatedRegularPay.getD ⟨0,0,0,0⟩
  guard (!separate || (g.federalIncome == 0 && g.stateIncome == 0 && s.separatelyStated &&
    (q.method == .ordinary || q.method == .manualBracket)))
  guard ((!s.flatUS || low == 0 || (s.separatelyStated && (before.regularWithheldThisOrLastYear ||
    (g.federalIncome > 0 && standard > 0)))) &&
    (!s.flatCA || (s.separatelyStated && g.stateIncome == 0)))
  guard (separate || ((g.federalIncome > 0 || low == 0 || s.flatUS || w.noTaxLastAndThisYear) &&
    (g.stateIncome > 0 || s.ca == 0 || s.flatCA || q.de4.validExemption)))
  let subject := payUnderCertificate q low
  let target ← if subject == 0 then pure 0 else periodUS q.period w q.method subject
  let us := target-regular.federalAlreadyWithheld
  let voluntary := if separate then 0 else min us w.extraCents
  let lower := if s.flatUS && !w.noTaxLastAndThisYear then payrollPercent low 2200 else 0
  let federal := us-voluntary+lower+payrollPercent (s.us-low) 3700
  let stateSubject := g.stateIncome + if s.flatCA then 0 else s.ca
  let stateAll := if stateSubject == 0 then 0 else
    periodCA q.period q.de4 (stateSubject+regular.californiaBase) - regular.californiaAlreadyWithheld
  let stateAdditional := if separate then 0 else min stateAll q.de4.extraCents
  let stateBonus := if !s.flatCA || q.de4.validExemption then 0
    else payrollPercent s.ca (if s.stockOptionOrBonus then 1023 else 660)
  let state := stateAll-stateAdditional+stateBonus
  let ytd := combineCash before.wages covered
  let old := cumulativeTaxWages before.wages
  let due := cumulativeTaxWages ytd
  let mandatory : PayrollCash := ⟨federal,state,due.social-old.social,
      due.medicare-old.medicare,due.disability-old.disability⟩
  -- §31.3402(i)-1(a)(1). Mandatory state, federal and local charges
  -- consume the available pay before a voluntary increase.
  let left := q.cashAfterOtherRequiredCharges-withheldTotal mandatory
  let extra := min left voluntary
  let extraCA := min (left-extra) stateAdditional
  let required := {mandatory with federalIncome := federal+extra,stateIncome := state+extraCA}
  guard (q.actual.isSome || withheldTotal required ≤ q.cashAfterOtherRequiredCharges)
  let withheld := q.actual.getD required
  let fromWages := g.federalIncome > 0 && standard > 0 && withheld.federalIncome > lower+payrollPercent (s.us-low) 3700
  return ⟨covered,required,withheld,extra,extraCA,regularUSTaxCents ytd-regularUSTaxCents before.wages,fromWages⟩

def checkWages (gross : Nat) : PayrollCash :=
  let n := 100*gross
  ⟨n,n,n,n,n⟩

def wageStub (month gross : Nat) : WagePayment :=
  {paidOn := ⟨2025,month,1⟩,period := .monthly,wages := checkWages gross,
   cashAfterOtherRequiredCharges := 100*gross}

def crossingBonus (allAtTop : Bool) : SupplementalWages :=
  {us := 500000,ca := 500000,separatelyStated := true,flatUS := true,flatCA := true,
   stockOptionOrBonus := true,allAtTopOnCrossing := allAtTop}

def millionPayday (allAtTop : Bool) :=
  let prior : EarlierPay := ⟨checkWages 1100000,99800000,true⟩
  let e := {wageStub 12 5000 with
    wages := {checkWages 5000 with federalIncome := 0,stateIncome := 0},
    supplemental := crossingBonus allAtTop}
  paycheck prior e

theorem million_crossing_options :
    (millionPayday false).map (·.required.federalIncome) =
      some (Withheld.extraUS ⟨998000,5000,true,true,true⟩) ∧
    (millionPayday false).map (·.required.stateIncome) =
      some (Withheld.extraCA ⟨998000,5000,true,true,true⟩) ∧
    (millionPayday true).map (·.required.federalIncome) = some 185000 ∧
    (millionPayday true).map (fun a => (a.required.social,a.required.medicare,a.employerFica)) =
       some (0,11750,7250) := by decide +kernel

theorem extra_withholding_stops_at_available_pay :
    (paycheck {} {wageStub 1 1000 with w4 := {extraCents := 100000}}).map
      (fun t => (t.usVoluntary,withheldTotal t.required)) = some (91150,100000) :=
    by decide +kernel

end TaxLaw.BusinessCreditsLaw
