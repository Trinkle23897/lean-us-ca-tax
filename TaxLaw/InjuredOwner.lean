import TaxLaw.VeteranIncome
namespace TaxLaw.Subclauses
open Lean
-- Single full owner at principal residence throughout the period.
-- A valid, timely alternative homeowner's claim must be established
-- separately. No bond or direct charges, mixed use or special roll.
open California.Property
structure InjuredOwner where
  pay2025 : DisabilityHome
  service : Service
  injury : Injury
  household2024 : Postponement.Household
  base : Base
  marketValue : Nat
  fullPrincipalValidYearAndTimelyClaim : Bool
  annuallyClaimedLowIncome : Bool
  homeownerIfDenied : Bool
  entireBillPaidInDecember : Bool
  deriving Repr,ToJson,FromJson
def propertyRoute (p : InjuredOwner) (service : Bool) : Exemption :=
  if service then .disabledVeteran (thresholdDollars (priorIncome p.household2024)) p.annuallyClaimedLowIncome
    else if p.homeownerIfDenied then .homeowner else .none
def issuedRoll (p : InjuredOwner) (qualified : Bool) :=
  CountyCharge.secured ⟨p.base,p.marketValue,propertyRoute p qualified,0,0⟩
theorem no_added_homeowner (p : InjuredOwner) :
    (issuedRoll p true).exemptCents =
      min (if p.annuallyClaimedLowIncome ∧ priorIncome p.household2024 ≤ 7871800
              then 26295000 else 17529800) (assessedCents p.base p.marketValue) := prior_tier ..
theorem no_federal_substitution (p : InjuredOwner) (newPay : DisabilityHome) (yes : Bool) :
    issuedRoll {p with pay2025:=newPay} yes = issuedRoll p yes := rfl
def outlays (b : Bill) (p : InjuredOwner) : List Parcel.Remitted :=
  if p.entireBillPaidInDecember then [⟨⟨2025,12,1⟩,b.basicCents,0,0,0⟩] else []
theorem paid_effect (b : Bill) (p : InjuredOwner) :
    Parcel.paidEligible (outlays b p) = if p.entireBillPaidInDecember then b.basicCents else 0 := by
  cases h : p.entireBillPaidInDecember <;> simp [h,outlays,Parcel.paidEligible,Parcel.entries25,Parcel.allowedComponents]

structure VeteranReturn where
  household2024Cents : Int
  veteranAllowed : Bool
  billing : Bill
  propertyPaid2025Cents : Nat
  income : HomeResult
  deriving Repr,ToJson
def veteranAndCredit (q : InjuredOwner) : Except String VeteranReturn := do
  let z := q.injury
  if !q.fullPrincipalValidYearAndTimelyClaim || q.pay2025.onJoint.isSome ||
      z.left.acuityDenominator == 0 || z.right.acuityDenominator == 0 then
    throw "Check eligibility at lien date, ownership, timely claims and sensory findings."
  let some ok := Relief.meets (armedClaim q.service z) | throw "Check authorized disability rating."
  let b := issuedRoll q ok
  let items := outlays b q
  let base := disabilityBase q.pay2025
  let ledger := Parcel.addProperty items ⟨true,0,[],0,0,none,.income,0,0,none,0⟩
  let p ← Personal.calculate {base with localTaxes? := some ledger}
  return ⟨priorIncome q.household2024,ok,b,Parcel.paidEligible items,← reviewedSchedule q.pay2025 p⟩

def sampleInjury (rate : Nat) : Injury :=
  ⟨⟨20,20,85000⟩,⟨20,20,85000⟩,.intact,.intact,.intact,.intact,true,true,rate,false⟩
def ratedClaim (vaCents rating : Nat) (irs : Bool) : InjuredOwner :=
  ⟨w2R false irs 0,⟨.navy,true,.war,true⟩,sampleInjury rating,withVeteransBenefit vaCents,
    .newlyEstablished 1803000,1803000,true,true,true,true⟩
theorem claim_edge :
    (issuedRoll (ratedClaim 871800 100 true) true).basicCents = 1540050 ∧
    (issuedRoll (ratedClaim 871801 100 true) true).basicCents = 1627702 :=
    by decide +kernel
end TaxLaw.Subclauses
