import TaxLaw.CountyDeferralTests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open CountyDeferral
deriving instance Repr, ToJson, FromJson for Impound

/-- One rate period on the eligible principal, one payment applied
to the oldest secured amounts first. Accounts supplied oldest first. -/
structure CountyLoan where
  granted : SeniorCountyClaim
  firstPayment : Date
  priorDebtsCents : List Nat
  priorPrincipalCents : Nat
  yieldBP : Nat
  chargeableDays : Nat
  daysInYear : Nat
  thisDay : Date
  receivedCents : Nat
  released : Bool := false
  releaseFeeCents : Nat := 0
  noticeReceived : Bool := true
  recordEntered : Bool := true
  recorded : Bool := true
  death : Bool := false
  successorApproved : Bool := false
  nextWindowEnd : Date
  ceasedOwnership : Bool := false
  ceasedResidence : Bool := false
  currentValue : Nat
  currentLiens : Nat
  refinanceEquityDeclineBP : Nat := 0
  error : Bool := false
  mortgage : Impound
  federalMandate : Bool := false
  governmentCredit : Bool := false
  countyLetterSubmitted : Bool := false
  deriving Repr, ToJson, FromJson

namespace CountyLoan
def newCents (x : CountyLoan) := 100*x.granted.result.deferredDollars
def principal (x : CountyLoan) := x.priorPrincipalCents+x.newCents
def interest (x : CountyLoan) : Option Nat := do
  guard (x.firstPayment.valid && x.thisDay.valid && x.firstPayment.stamp≤x.thisDay.stamp &&
    x.priorPrincipalCents≤x.priorDebtsCents.sum && x.daysInYear>0 && x.chargeableDays≤x.daysInYear)
  return accrualCents x.principal x.yieldBP x.chargeableDays x.daysInYear
def balance (x : CountyLoan) : Option (List Nat) :=
  x.interest.map fun i=>payOldest (x.priorDebtsCents++[x.newCents,i]) x.receivedCents
def insufficient (x : CountyLoan) := !sufficientEquity x.currentValue x.currentLiens
def matures (x : CountyLoan) :=
  maturity x.death x.successorApproved x.ceasedOwnership x.ceasedResidence x.insufficient
    (x.refinanceEquityDeclineBP≥500) x.error x.thisDay x.nextWindowEnd
def lenderTerms (x : CountyLoan) : Impound :=
  { x.mortgage with
    furnishedEvidence:=x.countyLetterSubmitted || x.mortgage.furnishedEvidence
    compelledByFederalOrGovernmentCredit:=x.federalMandate || x.governmentCredit }
def records (x : CountyLoan) : List EstimateLine :=
  let required := taxLine x.noticeReceived
  [metTest x.noticeReceived,required "Describe the parcel.",required "Identify every record owner.",
   required "Mark deferred taxes on the assessment record.",taxLine x.recordEntered "Forward the notice for recording.",
   taxLine (x.recorded && x.ceasedOwnership) "Notify the treasurer or tax collector of changed ownership."]
def amount (z : Option Nat) := installmentLine z.isSome (z.getD 0) ++
  missingEstimate z.isNone "Verify principal, dates and day-count information."
def change (x : CountyLoan) : List EstimateLine :=
  [installmentLine true x.receivedCents ++ taxLine true "Apply oldest first.",
   amount (x.interest.map (·+x.newCents)),amount (x.balance.map List.sum)]
def release (x : CountyLoan) : List EstimateLine :=
  let endLien := x.recorded && (x.released || x.balance.any (fun l=>l.sum==0))
  [metTest endLien,installmentLine endLien x.releaseFeeCents ++ taxLine endLien "Record conclusive release and add cost.",
   taxLine endLien "Remove §2514 entry from bill.",taxLine endLien "Remove §2515 assessment entry."]
def accelerate (x : CountyLoan) : List EstimateLine :=
  let m := x.matures
  let due := quarterDate m.isSome (m.getD x.thisDay)
  let t := metTest
  [t (x.death && !x.successorApproved) ++ due,due ++ amount (x.balance.map List.sum),
   t x.ceasedOwnership,t x.ceasedResidence,t x.insufficient,t (x.refinanceEquityDeclineBP≥500),t x.error]
def keep (x : CountyLoan) : List EstimateLine :=
  [taxLine x.recorded "Retain owner, description, lien number and amount.",
   taxLine true "Protect information except required disclosure under §408."]
def rate (x : CountyLoan) : List EstimateLine :=
  let start : Date := {x.firstPayment with day:=1}
  let next := ISO.afterMonths {x.thisDay with day:=1} 1
  [rateAtRow true (ratePercent x.yieldBP) 100,quarterDate x.firstPayment.valid start ++
   quarterDate (x.thisDay.valid && x.receivedCents>0) next,amount x.interest]
def impounds (x : CountyLoan) : List EstimateLine :=
  let (old,bar,refund,protection) := lender x.lenderTerms
  let (c,d) := refund.getD (0,x.thisDay)
  [taxLine old "Continue original payment duty.",
   taxLine bar "No new impound requirement.",metTest x.federalMandate,metTest x.governmentCredit,
   metTest x.mortgage.impairsExpressAgreement,installmentLine refund.isSome c ++ quarterDate refund.isSome d,
   taxLine protection "No sale for nonpayment of deferred taxes. Supply evidence to each lender.",metTest x.countyLetterSubmitted]
end CountyLoan

def refinancedCounty (dropBP : Nat) : CountyLoan :=
  { granted:=proceedsForCounty 10500,firstPayment:=⟨2025,10,5⟩,priorDebtsCents:=[100000],
    priorPrincipalCents:=100000,yieldBP:=550,chargeableDays:=31,daysInYear:=365,
    thisDay:=⟨2025,10,30⟩,receivedCents:=150000,nextWindowEnd:=⟨2026,12,10⟩,
    currentValue:=500000,currentLiens:=300000,refinanceEquityDeclineBP:=dropBP,
    mortgage:=⟨false,true,false,false,⟨2025,10,6⟩,30000⟩ }

theorem loan_calendar_and_priority :
    (refinancedCounty 499).balance=some [0,350000,3397] ∧
    (refinancedCounty 499).matures=none ∧
    (refinancedCounty 500).matures=some ⟨2025,10,30⟩ := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
