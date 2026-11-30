import TaxLaw.EstimateAdjustmentDay
import TaxLaw.CaliforniaCompanyEstimates

namespace TaxLaw.CorporateEarningsLaw
open Lean
open Payments (Four)
open Advance (Entity Periods)

structure EstimateRegime where
  ca : Bool
  kind : Entity
  financial : Bool
  minimum : Nat
  deriving FromJson, ToJson, Repr
def corporateRate (t : EstimateRegime) :=
  if t.ca then EnterpriseLaw.regularBps t.financial else 2100
def roundDollars (x : Rat) := (2*x.num.toNat+x.den)/(2*x.den)
def sufficientCents (x : Rat) := (100*x.num.toNat+x.den-1)/x.den
def exactFraction (q : Rat) := (q.num,q.den)

-- Inputs to both Schedule A and Form 5806. NOL adjustments and
-- extraordinary items excluded from the period can enter after
-- annualization. Additional taxes and eligible credits are the
-- amounts on the applicable worksheet, after limitations and relief.
structure WorksheetTax where
  afterScalingIncome : Int := 0
  specialRegimeRegularTax : Option Nat := none
  otherTaxes : Nat := 0
  credits : Nat := 0
  periodAdjustmentsAndCreditLimitsEstablished : Bool
  deriving FromJson, ToJson, Repr
def worksheetReady (t : EstimateRegime) (x : WorksheetTax) :=
  x.periodAdjustmentsAndCreditLimitsEstablished &&
    ((t.kind == .ordinary) == x.specialRegimeRegularTax.isNone)
def annualRegularDollars (t : EstimateRegime) (x : WorksheetTax) (income : Rat) :=
  x.specialRegimeRegularTax.getD (roundDollars (income * corporateRate t / 10000))

structure AttributedFraction where
  votingBP : Nat
  valueBP : Nat
  deriving Repr, FromJson, ToJson
def eitherShare (s : AttributedFraction) := max s.votingBP s.valueBP
structure REITTiming where
  recipient : AttributedFraction
  upToFiveOwners : AttributedFraction
  ordinaryDuringPeriod : Nat
  partnershipTimingDuringPeriod : Nat
  deriving Repr, FromJson, ToJson
def partnershipTiming (r : REITTiming) :=
  Advance.similarToPartnership (eitherShare r.recipient) (eitherShare r.upToFiveOwners)
def reitAmount (r : REITTiming) :=
  if partnershipTiming r then r.partnershipTimingDuringPeriod else r.ordinaryDuringPeriod

structure Elected951 where
  openingOwnership958 : AttributedFraction
  precedingGross : Nat
  precedingCredit : Nat
  secondPrecedingGross : Nat
  secondPrecedingCredit : Nat
  deriving FromJson, ToJson, Repr
def ratableItem (k : Fin 4) (p : Elected951) (credit : Bool) :=
  let a := if credit then p.precedingCredit else p.precedingGross
  let b := if credit then p.secondPrecedingCredit else p.secondPrecedingGross
  (Advance.subpartF true k (eitherShare p.openingOwnership958) a b).getD 0
def foreignRatable (k : Fin 4) (sources : List Elected951) (credit : Bool) :=
  (sources.map (fun p => ratableItem k p credit)).sum

structure AnnualIncomeSlice where
  includedMonths : Nat
  -- Excludes REIT dividends listed below and amounts entering
  -- under the §951 ratable election. Without that election, include
  -- the §951(a) items and related credits on partnership timing.
  taxable : Int
  adjustedFinancialStatementOrCAAMTI : Int := 0
  modified59A : Int := 0
  reits : List REITTiming := []
  worksheet : WorksheetTax
  deriving FromJson, ToJson, Repr
structure AnnualIncomeMethod where
  choice : Periods
  timelyElection : Bool
  -- Each election in this list is separately timely. Only federal
  -- §511 organizations and private foundations may use this list.
  charityFirstOptionInstallments : List Nat := []
  elected951ForYear : List Elected951 := []
  electedCreditsFullyAllowable : Bool := false
  periods : List AnnualIncomeSlice
  deriving FromJson, ToJson, Repr
def choiceFor (x : AnnualIncomeMethod) (k : Fin 4) :=
  if x.charityFirstOptionInstallments.contains (k.val+1) then Periods.first else x.choice
def allowedAnnualMonths (t : EstimateRegime) (x : AnnualIncomeMethod) (k : Fin 4) : Option Nat := do
  guard (x.charityFirstOptionInstallments.isEmpty ||
    (!t.ca && Advance.charity t.kind && x.choice == .standard && x.timelyElection &&
      x.charityFirstOptionInstallments.all (fun i => 1 ≤ i && i ≤ 4)))
  let v ← Advance.months t.ca t.kind (choiceFor x k) x.timelyElection
  return Advance.part v k
def percentThrough (ca : Bool) (k : Fin 4) :=
  if ca then Advance.part ⟨30,70,70,100⟩ k else 25*(k.val+1)
structure AnnualIncomeTax where
  throughMonth : Nat
  periodIncome : Int
  incomeNumeratorDenominator : Int × Nat
  adjustedBooksOrAMTI : Int × Nat
  modifiedIncome : Int × Nat
  elected951IncomeCents : Nat
  elected951CreditsCents : Nat
  netAnnualTax : Nat
  cumulativeTargetCents : Nat
  deriving DecidableEq, Repr, ToJson
def annualProjection (t : EstimateRegime) (x : AnnualIncomeMethod) (k : Fin 4) : Option AnnualIncomeTax := do
  guard (x.periods.length == 4 && (!t.ca || x.elected951ForYear.isEmpty) &&
    x.elected951ForYear.all (fun p => eitherShare p.openingOwnership958 ≤ 10000))
  let p ← x.periods[k.val]?
  let n ← allowedAnnualMonths t x k
  guard (p.includedMonths == n && worksheetReady t p.worksheet &&
    p.reits.all (fun r => eitherShare r.recipient ≤ 10000 && eitherShare r.upToFiveOwners ≤ 10000))
  let period := p.taxable + (p.reits.map reitAmount).sum
  let adjust := fun (a : Int) => 12*(a:Rat)/n
  let elected := foreignRatable k x.elected951ForYear false
  let credits := foreignRatable k x.elected951ForYear true
  guard (credits == 0 || x.electedCreditsFullyAllowable)
  let tax := p.worksheet
  let taxable := adjust period + tax.afterScalingIncome + (elected:Rat)/100
  let annual := annualRegularDollars t tax taxable
  let net := max t.minimum (annual+tax.otherTaxes-tax.credits-(credits+50)/100)
  let target := max (100*t.minimum) (percentThrough t.ca k*net)
  return ⟨n,period,exactFraction taxable,exactFraction (adjust p.adjustedFinancialStatementOrCAAMTI),
    exactFraction (adjust p.modified59A),elected,credits,net,target⟩

def normalEstimate (ca : Bool) : EstimateRegime := ⟨ca,.ordinary,false,if ca then 800 else 0⟩
def ordinaryProjection : WorksheetTax := {periodAdjustmentsAndCreditLimitsEstablished := true}
def realizedDuring (ca : Bool) (month : Nat) : AnnualIncomeMethod :=
  let periods := [3,3,6,9].map fun n =>
    let income : Int := if n < month then 0 else if ca then 100000 else 91160
    AnnualIncomeSlice.mk n income 0 0 [] ordinaryProjection
  ⟨.standard,true,[],[],false,periods⟩
def foreignEstimates (holder : Nat) : Elected951 :=
  ⟨⟨4000,holder⟩,10000,1000,5000,500⟩
theorem strict_control_prior_switch :
    ratableItem 1 (foreignEstimates 5000) false = 500000 ∧
    ratableItem 1 (foreignEstimates 5001) false = 575000 ∧
    ratableItem 2 (foreignEstimates 5001) true = 115000 ∧
    reitAmount ⟨⟨800,1000⟩,⟨5000,4200⟩,200,90⟩ = 90 ∧
    reitAmount ⟨⟨800,999⟩,⟨5000,4200⟩,200,90⟩ = 200 := by decide +kernel
theorem projection_election_limits :
    let x := {realizedDuring false 5 with charityFirstOptionInstallments := [2]}
    allowedAnnualMonths ⟨false,.privateFoundation,false,0⟩ x 1 = some 4 ∧
    allowedAnnualMonths ⟨false,.privateFoundation,false,0⟩ x 2 = some 6 ∧
    allowedAnnualMonths (normalEstimate false) x 1 = none ∧
    allowedAnnualMonths (normalEstimate true)
      {realizedDuring true 5 with choice := .second,timelyElection := false} 0 = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
