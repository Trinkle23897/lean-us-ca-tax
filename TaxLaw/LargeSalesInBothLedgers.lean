import TaxLaw.RecognizingInstallmentObligations

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TopInstallmentClass
  | ordinaryIndividual | capitalIndividual | section1250 | collectible | company (bank : Bool)
  deriving Repr, ToJson, FromJson

def installmentHighest (ca : Bool) (kind : TopInstallmentClass) : Nat :=
  match kind with
  | .company bank => if ca then SmallFirm.cRate true bank else 2100
  | .ordinaryIndividual => if ca then 1230 else 3700
  | .capitalIndividual => if ca then 1230 else 2000
  | .section1250 => if ca then 1230 else 2500
  | .collectible => if ca then 1230 else 2800

/-- Calendar-year 2025, single character of residual gain. Use distinct
    adjusted costs, recapture and payment histories for the same disposition. -/
structure SaleInTwoBooks where
  federal : InstallmentPath
  stateCost : Nat
  stateRecapture : Nat
  stateExclusion : Nat
  stateRecognizedBefore : Nat
  stateOutstandingDeemed : Nat
  rate : TopInstallmentClass
  saleAndAggregationReviewed : Bool
  deriving Repr, ToJson, FromJson

def stateInstallmentPath (x : SaleInTwoBooks) : InstallmentPath :=
  let s := x.federal.first.sale
  let adjusted := {s with adjustedCost := x.stateCost, annualRecapture := x.stateRecapture, homeExclusion := x.stateExclusion}
  { x.federal with
    first := {x.federal.first with sale := adjusted},
    recognizedBefore := x.stateRecognizedBefore, previouslyDeemedOutstanding := x.stateOutstandingDeemed }

def chargeInBook (ca : Bool) (kind : TopInstallmentClass) (p : InstallmentPath) (q : RecognizedThisYear) :=
  if p.outstandingAt2025Close then
    Accounts.surcharge (installmentScope453 p q.deferred) (installmentHighest ca kind) 700
  else 0

structure InstallmentReports where
  federal : RecognizedThisYear
  california : RecognizedThisYear
  stateGainAdjustment : Int
  federalInterest453A : Nat
  californiaInterest453A : Nat
  deriving Repr, ToJson, DecidableEq

def saleInTwoBooks (x : SaleInTwoBooks) : Option InstallmentReports := do
  guard x.saleAndAggregationReviewed
  let federal ← eventOnNote x.federal
  let state := stateInstallmentPath x
  let ca ← eventOnNote state
  return ⟨federal,ca,(ca.gainNow:Int) - federal.gainNow,
    chargeInBook false x.rate x.federal federal, chargeInBook true x.rate state ca⟩

def bothInstallmentsRule (k : String) (x : SaleInTwoBooks) : Option (Resolution InstallmentReports) :=
  if ["US:453","US:453A","24667"].contains k then
    (saleInTwoBooks x).map (fun r => .onlyWhen true r r) else none

theorem bothInstallments_cases (k : String) (q : SaleInTwoBooks) (r : InstallmentReports) :
    resolve (bothInstallmentsRule k) q = some r ↔ permits (bothInstallmentsRule k) q r :=
  prescribed_effect _ _ _

def chargeAndPledge (x : SaleInTwoBooks) : List Finding :=
  let f := x.federal
  let v := eventOnNote f
  let r := v.getD default
  let s := installmentScope453 f r.deferred
  let valid := v.isSome && x.saleAndAggregationReviewed
  let applies := valid && relevant s && qualifies f.first.kind
  let face := s.originFaceGrouped
  let interest := applies && s.outstandingAtOriginationYearEnd && f.outstandingAt2025Close && face > 5000000
  let amount := chargeInBook false x.rate f r
  let bp := installmentHighest false x.rate
  let pledge := applies && f.securedLoan.isSome
  let rule := instructionIf true
  [instructionIf applies "Apply §453A." ++ reviewIf (!valid) "Verify installment, aggregation and calendar year.",
   amountIf valid amount,
   instructionIf applies "Apply pledging independently of group face threshold.",
   amountIf valid s.totalSalePriceGrouped ++ instructionIf (s.totalSalePriceGrouped ≤ 150000) "Exclude small transaction.",
   instructionIf interest "Origin year meets additional interest criteria.",
   instructionIf s.outstandingAtOriginationYearEnd "Outstanding at close of origin year.",
   amountIf valid face,
   rule "Aggregate §52(a),(b) groups for origin and percentage.",
   rule "Exclude listed obligations.",
   instructionIf s.personalUseIndividual "Individual personal use.",
   instructionIf s.farmingUseOrProduction "Farm use or production.",
   instructionIf s.dealerTimeshareLots "Separate §453(l)(3) interest.",
   rule "Group sales and exchanges in same or related series.",
   amountIf interest amount,
   shareIf interest ((face-5000000)*bp*700*r.deferred) (face*100000000),
   shareIf interest ((face-5000000)*bp*r.deferred) (face*10000),
   ratioIf interest 700 10000,
   shareIf interest (bp*r.deferred) 10000,
   amountIf valid r.deferred,
   ratioIf interest bp 10000,
   rule "Apply §1(h) maximum for individual long-term category.",
   ratioIf interest (face-5000000) face,
   amountIf interest (face-5000000),
   amountIf interest face,
   rule "Consider in otherwise permitted interest deduction.",
   rule "Apply Treasury rules including pass-through obligations.",
   amountIf pledge r.accelerated,
   optionalDate (f.securedLoan.map (·.secured)),
   optionalDate (f.securedLoan.map (·.received)),
   amountIf pledge (contract f.first.sale - (r.recognizedPayments-r.accelerated)),
   amountIf valid (contract f.first.sale),
   amountIf pledge (r.recognizedPayments-r.accelerated),
   amountIf valid r.remainingCredit,
   rule "Direct security includes right to satisfy principal or interest with obligation.",
   rule "Prescribe anti-avoidance rules.",
   rule "Disallow installment use to circumvent through affiliates, intermediaries or pass-throughs.",
   rule "May look through sale of pass-through interest to proportionate assets."]

def corporationSellsLand (face : Nat) : SaleInTwoBooks :=
  let p := { pledgeAfterSale 60000 with
    outstandingAtOriginClose := true, outstandingAt2025Close := true, originFaceGrouped := face }
  ⟨p,240000,0,0,0,0,.company false,true⟩

def twoSaleCharges (face : Nat) :=
  (saleInTwoBooks (corporationSellsLand face)).map (fun r =>
    (r.stateGainAdjustment,r.federalInterest453A,r.californiaInterest453A))

theorem deferred_tax_uses_separate_state_gain_and_maximum_rate :
    twoSaleCharges 5000000 = some (-10000,0,0) ∧
    twoSaleCharges 10000000 = some (-10000,1103,371) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
