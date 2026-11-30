import TaxLaw.CompanyBusinessTests
import TaxLaw.HolderElectionsAndCoupons

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

/-- One accrual period. Adjusted opening basis already accounts for
    pre-election premium. Yield corresponds to the chosen payment date. -/
structure CallableIssue where
  bond : HeldPremium
  issued : California.Date
  acquired : California.Date
  earlierCall : Option California.Date := none
  callAmount : Nat := 0
  useCallYield : Bool := false
  redeemedAtCall : Bool := false
  lossBasisJan1NetConversion : Nat := 0
  earlierAmortizedInCallYear : Nat := 0
  regulatoryOverride : Bool := false
  deriving Repr, ToJson, FromJson

def stateCoupon (x : CallableIssue) : DebtCost.Coupon :=
  {underlyingBond x.bond with
    principalAtMaturityCents := if x.useCallYield then x.callAmount else x.bond.principal}

def bondTermsVerified (x : CallableIssue) :=
  let b := stateCoupon x
  !x.regulatoryOverride && x.issued.valid && x.acquired.valid && x.issued.stamp≤x.acquired.stamp &&
    (!(x.useCallYield || x.redeemedAtCall) || x.earlierCall.isSome) &&
    !x.earlierCall.any (fun d => !d.valid || d.stamp<x.acquired.stamp || x.callAmount==0) &&
    x.acquired.year≤x.bond.election.thisYear && DebtCost.couponOK b

def shortBondCalled (x : CallableIssue) :=
  let b := stateCoupon x
  b.taxable && b.electionCoversThisTaxableBond && x.issued.stamp>19510122 && x.acquired.stamp>19540122 &&
    x.redeemedAtCall && x.earlierCall.any (fun d =>
      d.year==x.bond.election.thisYear && d.stamp≤(ISO.afterMonths x.issued 36).stamp)

def shortCallPremium (x : CallableIssue) :=
  x.lossBasisJan1NetConversion - max x.callAmount x.bond.principal

def currentBondPremium (x : CallableIssue) :=
  if !bondTermsVerified x then none
  else
    let annual := if shortBondCalled x then shortCallPremium x - x.earlierAmortizedInCallYear else 0
    some (max annual (DebtCost.premium (stateCoupon x)))

def bondAllowanceRows (x : CallableIssue) : List Finding :=
  let p := currentBondPremium x
  [centsIf p.isSome (p.getD 0) ++ reviewIf p.isNone "Verify bond, adjusted basis, yield and any regulatory override.",
   instructionIf x.bond.taxableInThisJurisdiction "The general deduction is replaced by the §24363.5 coupon offset absent regulatory override.",
   amountIf (!x.bond.taxableInThisJurisdiction) 0]

def bondAmountRows (x : CallableIssue) : List Finding :=
  let b := stateCoupon x
  let p := currentBondPremium x
  let ok := p.isSome
  let cents := centsIf ok
  [cents (DebtCost.remainingPremium b),cents x.bond.adjustedCentsBeforePeriod,cents b.principalAtMaturityCents,
   instructionIf ok "Account for unamortized premium of periods before §24360 applied.",
   cents x.bond.conversionValueInThatBasis,
   cents (p.getD 0) ++ centsIf (ok && shortBondCalled x) (shortCallPremium x),
   ratioIf ok b.yieldPerPeriodTimesTenMillion 10000000,
   cents b.adjustedAcquisitionAtOpenCents,
   cents (DebtCost.interestYield b) ++ instructionIf ok "Compound at each §1272(a)(5) accrual period end.",
   instructionIf (ok && x.useCallYield) "Treat as matured and reissued at the earlier call for the amount payable." ++
     optionalDate (if ok && x.useCallYield then x.earlierCall else none)]

def couponElectionRows (x : CallableIssue) : List Finding :=
  let b := stateCoupon x
  let on := b.taxable && b.electionCoversThisTaxableBond
  [instructionIf on "Apply §§24360–24363.5 to this taxable bond.",
   instructionIf on "FTB election binds all taxable bonds held at first year opening or later acquired through permitted revocation." ++
     countIf (x.bond.election.revocationWithConsentYear.isSome) (x.bond.election.revocationWithConsentYear.getD 0)]

def interestNetRows (x : CallableIssue) : List Finding :=
  let b := stateCoupon x
  let p := currentBondPremium x
  let ok := p.isSome && b.taxable && b.electionCoversThisTaxableBond
  let allocated := min (p.getD 0) b.couponCents
  [instructionIf ok "Apply the interest offset in lieu of separate deduction.",
   centsIf ok allocated ++ reviewIf (ok && p.getD 0>allocated) "Review allocation among other interest payments and excess premium regulations.",
   centsIf ok (b.couponCents-allocated) ++ amountIf ok 0,
   instructionIf b.taxable "Interest included in gross income."]

def electedCoupon : CallableIssue :=
  {bond := premiumExample true false, issued := ⟨2022,1,4⟩, acquired := ⟨2024,1,4⟩}
def calledCoupon (day : Nat) : CallableIssue :=
  {electedCoupon with
    earlierCall := some ⟨2025,1,day⟩, callAmount := 9900000, redeemedAtCall := true,
    lossBasisJan1NetConversion := 11000000}

theorem call_date_and_higher_redemption :
    shortBondCalled (calledCoupon 4) = true ∧ shortBondCalled (calledCoupon 5) = false ∧
    currentBondPremium (calledCoupon 4) = some 1000000 ∧
    currentBondPremium {electedCoupon with bond := premiumExample true true} = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
