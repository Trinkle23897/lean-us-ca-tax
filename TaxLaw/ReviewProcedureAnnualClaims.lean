import TaxLaw.ReviewProcedureCommon
import TaxLaw.LicenseValue
import TaxLaw.RefundBoth

namespace TaxLaw.ReviewProcedure
open Lean
open California (Date)

structure ClassSchedule where
  registration : Date
  costPriceCents : Nat
  registrationYearNumber : Nat
  subjectToVehicleLicenseFee : Bool
  trailer5014_1a : Bool
  trailerCoachMovedUnder35790 : Bool
  firstSold : Option Date
  deriving Repr, ToJson, FromJson

def specialClass (v : ClassSchedule) :=
  v.trailerCoachMovedUnder35790 && v.firstSold.any (fun d => d.stamp ≥ 19660101)

-- Stats. 2004, ch. 211, §32. This date gates the class schedule, not
-- the separate percentage rate of the vehicle license fee.
def classStarts : Date := ⟨2004,8,5⟩
def classApplies (v : ClassSchedule) :=
  v.registration.valid && v.registration.stamp ≥ classStarts.stamp &&
    v.subjectToVehicleLicenseFee && !v.trailer5014_1a

def classMarket (v : ClassSchedule) : Option Nat := do
  guard (classApplies v && v.registrationYearNumber > 0 &&
    (!v.trailerCoachMovedUnder35790 || v.firstSold.any (fun d => d.valid && d.stamp ≤ v.registration.stamp)))
  return LicenseFees.midpointDollars v.costPriceCents *
    LicenseFees.valuePercent (specialClass v) v.registrationYearNumber

def classes (v : ClassSchedule) : Findings :=
  let market := classMarket v
  [showIf true (.date classStarts),
   showIf v.registration.valid (.finding "Class schedule operative for this vehicle" (classApplies v)),
   showIf (!v.registration.valid || (classApplies v && market.isNone))
     (.missing "Registration date, positive registration year number and permit coach's first sale date."),
   showIf (market.isSome && specialClass v) (.reference "RTC §10753.3 coach schedule"),
   showIf market.isSome (.units "scheduled market value, cents" (market.getD 0))]

def carClass : ClassSchedule := ⟨⟨2025,1,1⟩,6000000,1,true,false,false,none⟩
def classRule := ReviewEvidence.rule classes carClass

theorem vehicle_start_and_coach :
    classMarket {carClass with registration := ⟨2004,8,4⟩} = none ∧
    classMarket {carClass with registration := classStarts} = some 6010000 ∧
    classMarket {carClass with trailer5014_1a := true} = none ∧
    classMarket {carClass with trailerCoachMovedUnder35790 := true, firstSold := some ⟨2025,1,1⟩} =
      some 5108500 := by decide +kernel

inductive PremiumAction where
  | refundClaim | creditClaim | allowedCredit | paidRefund | prescribedOverpaymentNotice
  deriving Repr, ToJson, FromJson

structure PremiumRecovery where
  -- Original taxable return to which the cancellation or reduction relates.
  unextendedDue : Date
  filed : Option Date
  authorizedExtensionMonths : Nat
  cancelledOrReduced : Date
  protectedAction : PremiumAction
  taken : Date
  taxedReturnedPremiumCents : Nat
  taxableGrossPremiumInReceiptQuarterCents : Nat
  taxPreviouslyPaidOnExcessCents : Nat
  electRefund : Bool
  holidays : List Date
  deriving Repr, ToJson, FromJson

def premiumEnd (x : PremiumRecovery) : Option Date := do
  guard (x.cancelledOrReduced.valid && x.taken.valid && x.unextendedDue.valid &&
    x.cancelledOrReduced.stamp ≤ x.taken.stamp && x.holidays.all Date.valid &&
    x.filed.all (fun d => d.valid && d.stamp ≤ x.taken.stamp))
  let claim : Remedy.Claims := ⟨x.unextendedDue,x.filed,x.taken,x.authorizedExtensionMonths,[],0,0⟩
  Returns.following (Remedy.stateClaimEnd claim x.cancelledOrReduced) x.holidays

def premiumAmount100 (x : PremiumRecovery) : Option Nat := do
  let last ← premiumEnd x
  let tax := 3*(x.taxedReturnedPremiumCents-x.taxableGrossPremiumInReceiptQuarterCents)
  let amount := if x.electRefund then min tax (100*x.taxPreviouslyPaidOnExcessCents) else tax
  return if x.taken.stamp ≤ last.stamp then amount else 0

def premiumFollowup (x : PremiumRecovery) : Findings :=
  let last := premiumEnd x
  let timely := last.any (fun d => x.taken.stamp ≤ d.stamp)
  let amount := premiumAmount100 x
  let protection := match x.protectedAction with
    | .refundClaim | .creditClaim => "Taxpayer filed a claim in time"
    | .allowedCredit => "FTB allowed credit in time"
    | .paidRefund => "FTB refunded in time"
    | .prescribedOverpaymentNotice => "FTB mailed proposed overpayment on the prescribed form in time"
  [showDate last "Ordinary §19306 dates and closures, using cancellation or reduction for the one-year period.",
   showIf last.isSome (.finding protection timely),
   showIf (last.isSome && !timely) (.reference "RTC §§19306–19316. Check independent statutory periods, tolling and any earlier protective acts."),
   showIf (timely && amount.any (· > 0)) (if x.electRefund
      then .right "Refund tax paid on the excess."
      else .right "Carry the excess to a succeeding quarter as a credit without interest."),
   showIf amount.isSome (.ratio (amount.getD 0) 10000)]

def premiumYear : PremiumRecovery :=
  ⟨⟨2020,6,1⟩,some ⟨2020,6,1⟩,0,⟨2025,2,3⟩,.refundClaim,⟨2026,2,3⟩,
    300000,100000,6000,true,[]⟩
def premiumRule := ReviewEvidence.rule premiumFollowup premiumYear

set_option maxRecDepth 15000 in
theorem cancellation_controls_later_limit :
    premiumEnd premiumYear = some ⟨2026,2,3⟩ ∧ premiumAmount100 premiumYear = some 600000 ∧
    premiumAmount100 {premiumYear with taken := ⟨2026,2,4⟩} = some 0 ∧
    premiumAmount100 {premiumYear with taxPreviouslyPaidOnExcessCents := 5000} = some 500000 ∧
    premiumEnd {premiumYear with unextendedDue := ⟨2025,6,1⟩,filed := none} = some ⟨2029,6,1⟩ :=
  by decide +kernel
end TaxLaw.ReviewProcedure
