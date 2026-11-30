import TaxLaw.CompanySeasonalCycle

namespace TaxLaw.CorporateEarningsLaw
open Lean
open Advance (Entity TaxBase Past)
open California (Date)
open Payments (Four)

structure STaxItems where
  builtIn1374 : Nat
  passive1375 : Nat
  recapture1371d2 : Nat
  prior1375 : Nat
  deriving FromJson, ToJson, Repr
inductive EstimatedCompanyTax where
  | corporate (taxes : TaxBase) (waivedCAMT2025 : Nat) (foreignSubject881Rule : Bool)
  | exempt (privateFoundation : Bool) (taxes511OrFoundation : Nat) (otherApplicable : TaxBase)
  | sCorp (items : STaxItems)
  deriving FromJson, ToJson, Repr
def estimateClass : EstimatedCompanyTax → Entity
  | .corporate .. => .ordinary
  | .exempt foundation .. => if foundation then .privateFoundation else .exempt511
  | .sCorp .. => .sCorporation
def taxForEstimate : EstimatedCompanyTax → TaxBase
  | .corporate b .. => b
  | .exempt _ n b => {b with speciallyTreatedAs11 := n}
  | .sCorp s => {regularAnnualBase 0 with speciallyTreatedAs11 := s.builtIn1374+s.passive1375+s.recapture1371d2}
def withCAMTRelief (x : EstimatedCompanyTax) :=
  match x with
  | .corporate b waived _ => {b with amt55 := b.amt55-waived}
  | _ => taxForEstimate x
def estimateBaseValid : EstimatedCompanyTax → Bool
  | .corporate b waived foreign =>
      waived ≤ b.amt55 && b.speciallyTreatedAs11 == 0 && (foreign || b.foreign881IfRequired == 0)
  | .exempt _ _ b => b.speciallyTreatedAs11 == 0 && b.foreign881IfRequired == 0
  | .sCorp _ => true
def ordinaryRequired (x : EstimatedCompanyTax) (s : Past) :=
  match x with
  | .sCorp b => Advance.priorS (b.builtIn1374+b.recapture1371d2) b.passive1375
        (if s.fullYearReturnFiled then some b.prior1375 else none)
  | _ => Advance.regularPlan false s (Advance.amount (withCAMTRelief x) false) 0
def completePriorTests (ca : Bool) (p : Past) :=
  (!p.fullYearReturnFiled || !p.predecessorOrOwnTests.isEmpty) &&
    p.predecessorOrOwnTests.all (fun item =>
      0 < item.2 && item.2 ≤ 1000000 && (!ca || item.2 == 1000000))

structure DepositHistory where
  past : Past
  -- Own and predecessor histories cover all of the three preceding
  -- years in which the relevant companies existed. Their CA and US
  -- tax measures can differ, as can the allocated US limits.
  threeYearTestsAndPaymentCreditDatesVerified : Bool
  payments : List EstimatePayment
  methods : ProjectionMethods := {}
  deriving Repr, FromJson, ToJson
def depositHistoryComplete (ca : Bool) (s : DepositHistory) :=
  s.threeYearTestsAndPaymentCreditDatesVerified && completePriorTests ca s.past && validPayments s.payments
structure FederalDepositYear where
  current : EstimatedCompanyTax
  account : DepositHistory
  quick : Option QuickApplication := none
  calendarWithoutOtherWaiversVerified : Bool
  deriving Repr, FromJson, ToJson
def application6655 (x : FederalDepositYear) : Option AdjustmentYear :=
  x.quick.map fun q => ⟨paymentsBy EnterpriseLaw.calendar25.ends x.account.payments/100,q,taxForEstimate x.current⟩
structure FederalEstimatedPayments where
  taxBeforeRelief : Nat
  corporateAMTExcluded : Nat
  taxAfterRelief : Nat
  largeCompanyRule : Bool
  form2220ForCAMTPriorOrMethods : Bool
  regularTargetCents : Four
  periodicCalculations : List PeriodProjection
  requiredCents : Four
  payments : PaymentAccount
  adjustment : Option AdjustmentResult
  deriving DecidableEq, Repr, ToJson
def federalDepositAccount (x : FederalDepositYear) : Option FederalEstimatedPayments := do
  let source := x.current
  let s := x.account
  guard (x.calendarWithoutOtherWaiversVerified && estimateBaseValid source && depositHistoryComplete false s)
  let form := estimateClass source
  let base := Advance.amount (taxForEstimate source) false
  let current := Advance.amount (withCAMTRelief source) false
  let largeRule := form != .sCorporation && Advance.large false s.past
  let standard := ordinaryRequired source s.past
  let regime : EstimateRegime := ⟨false,form,false,0⟩
  let methods ← companyProjections regime s.methods
  let required := if current < 500 then zeroPayments else requiredAlternatives standard methods
  let ledger ← calendarAccount false form required zeroPayments s.payments
  let early ← match application6655 x with
    | none => pure none
    | some y => do
        guard (form == .ordinary && paymentsBy EnterpriseLaw.calendar25.ends s.payments % 100 == 0)
        (adjustedEstimates y).map some
  let earlier := largeRule && standard.first < 25*current
  let amtWaived := (taxForEstimate source).amt55 - (withCAMTRelief source).amt55
  let usedMethod := s.methods.annual.isSome || methods.any (fun v => v.seasonal.isSome)
  let file := amtWaived > 0 || (current ≥ 500 && (earlier || usedMethod))
  return ⟨base,amtWaived,current,largeRule,file,standard,methods,required,ledger,early⟩

def ordinaryCompanyEstimate (n : Nat) : EstimatedCompanyTax :=
  .corporate (regularAnnualBase n) 0 false
def noPastEstimate : Past := ⟨false,0,List.replicate 3 (0,1000000)⟩
def newFederalEstimate (tax : Nat) : FederalDepositYear :=
  ⟨ordinaryCompanyEstimate tax,⟨noPastEstimate,true,[],{}⟩,none,true⟩
def businessHistory (prior largeTest : Nat) : Past :=
  ⟨true,prior,[(largeTest,1000000),(0,1000000),(0,1000000)]⟩
def savedReturn (prior largeTest : Nat) : FederalDepositYear :=
  ⟨ordinaryCompanyEstimate 10000,⟨businessHistory prior largeTest,true,[],{}⟩,none,true⟩
def priorSZero := EstimatedCompanyTax.sCorp ⟨300,1200,100,0⟩
theorem different_prior_rules :
    (federalDepositAccount (savedReturn 4000 999999)).map (·.requiredCents) = some ⟨100000,100000,100000,100000⟩ ∧
    (federalDepositAccount (savedReturn 4000 1000000)).map (·.requiredCents) = some ⟨100000,400000,250000,250000⟩ ∧
    ordinaryRequired priorSZero (businessHistory 0 1000000) = ⟨10000,10000,10000,10000⟩ ∧
    ordinaryRequired priorSZero noPastEstimate = ⟨40000,40000,40000,40000⟩ := by decide +kernel
theorem minimum_and_camt :
    let base := {regularAnnualBase 400 with amt55 := 2500,beat59A := 99}
    let q := {newFederalEstimate 0 with current := .corporate base 2500 false}
    (federalDepositAccount q).map (fun t => (t.taxBeforeRelief,t.taxAfterRelief,t.requiredCents.sum)) = some (2999,499,0) ∧
    (federalDepositAccount (newFederalEstimate 500)).map (·.requiredCents.sum) = some 50000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
