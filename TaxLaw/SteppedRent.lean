import TaxLaw.InventoryAdoption
import TaxLaw.DeferredRent

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive Recovery467 where
  | three | five | seven | ten | fifteen | twenty | realty | rail
  deriving DecidableEq, Repr, ToJson, FromJson
def period467 : Recovery467 → Nat
  | .three => 3 | .five => 5 | .seven => 7 | .ten => 10
  | .fifteen | .twenty => 15 | .realty => 19 | .rail => 50

inductive RentVariation where | none | index | receipts | holiday | thirdParty | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure DisposedLease where
  saleExchangeOrConversion : Bool
  amountRealized : Nat
  fairMarketValue : Nat
  adjustedBasis : Nat
  alreadyOrdinary : Nat
  priorIfConstant : Int
  priorIncluded : Int
  exceptedUnderRegulations : Bool
  transferredBasis : Bool
  deriving Repr, ToJson, FromJson

def ordinaryRoom (v : DisposedLease) :=
  (if v.saleExchangeOrConversion then v.amountRealized else v.fairMarketValue) -
    v.adjustedBasis - v.alreadyOrdinary
def understated (v : DisposedLease) := (v.priorIfConstant-v.priorIncluded).toNat
def availableRentGain (v : DisposedLease) :=
  if v.exceptedUnderRegulations then 0 else ordinaryRoom v

/-- Equal end-of-half-year payments, no advances, contingent amounts or partial
periods. Compare cash and a unit annuity at the same terminal date and scale. -/
def annuity467 (rate110BP : Nat) (cash : List Nat) : Nat × Nat :=
  let n := 20000+rate110BP
  let z := cash.foldl (fun (a : Nat × Nat × Nat) v =>
    (n*a.1+v*a.2.2,n*a.2.1+a.2.2,20000*a.2.2)) (0,0,1)
  (z.1,z.2.1)

structure EqualPeriods where
  cashAtClose : List Nat
  throughPriorYear : Nat
  thisYear : Nat
  deriving Repr, ToJson, FromJson

/-- Compute the annual amounts when the level rent and every interim
interest amount are exact dollars. Other cases need a reviewed schedule. -/
def exactRents (rate110BP : Nat) (t : EqualPeriods) : Option (Nat × Int) := do
  let amounts := annuity467 rate110BP t.cashAtClose
  guard (t.thisYear > 0 && t.thisYear ≤ 2 &&
    t.throughPriorYear+t.thisYear ≤ t.cashAtClose.length && amounts.2 > 0 &&
    amounts.1 % amounts.2 == 0)
  let each := amounts.1 / amounts.2
  let mut balance : Int := 0
  let mut interest : Int := 0
  let mut i := 0
  for paid in t.cashAtClose.take (t.throughPriorYear+t.thisYear) do
    let numerator := balance * rate110BP
    guard (numerator % 20000 == 0)
    let earned := numerator / 20000
    balance := balance + earned + each - paid
    if i ≥ t.throughPriorYear then interest := interest + earned
    i := i+1
  return (each*t.thisYear,interest)

structure RentAgreement where
  tangible : Bool
  agreementDate : Nat
  effectiveDateGroupingAndRegulationsVerified : Bool
  groupedCash : Nat
  groupedOtherConsideration : Nat
  calendarPayment : Option (Nat × Nat)
  increases : Bool
  regulatoryPrepaidOrDecreasing : Bool
  lesseeOrRelatedInterestLastTwoYears : Bool
  regulatedTermWithoutIgnoredExtensionMonths : Nat
  excludedOptionalExtensionMonths : Nat
  recovery : Recovery467
  outside168 : Bool
  change : RentVariation
  regulatoryNoAvoidance : Bool
  principalTaxPurpose : Bool
  commissionerDisqualified : Bool
  expressAllocation : Bool
  afrBP : Nat
  published110SemiannualBP : Nat
  allocatedOrProportionalRent : Nat
  annualInterest : Int
  reviewedConstantAndInterest : Option (Nat × Int)
  equalSemiannualPeriods : Option EqualPeriods
  lessorDispositionInTerm : Option DisposedLease
  comparableServicePayments : Bool
  compensationExclusion : Bool
  stateOverride : Bool
  deriving Repr, ToJson, FromJson

def leaseTotal (x : RentAgreement) := x.groupedCash+x.groupedOtherConsideration
def longRent (x : RentAgreement) := x.lesseeOrRelatedInterestLastTwoYears ||
  4*x.regulatedTermWithoutIgnoredExtensionMonths > 36*period467 x.recovery
def disqualified467 (x : RentAgreement) :=
  longRent x && (x.increases || x.regulatoryPrepaidOrDecreasing) &&
    x.principalTaxPurpose && !x.regulatoryNoAvoidance && x.commissionerDisqualified &&
    (x.agreementDate ≥ 19990719 || leaseTotal x > 2000000)
def rentSchedule (x : RentAgreement) : Option (Nat × Int) := do
  let some t := x.equalSemiannualPeriods | x.reviewedConstantAndInterest
  guard (6*t.cashAtClose.length == x.regulatedTermWithoutIgnoredExtensionMonths &&
    t.cashAtClose.sum == x.groupedCash && x.groupedOtherConsideration == 0)
  let y ← exactRents x.published110SemiannualBP t
  guard (x.reviewedConstantAndInterest.all (fun v => v == y))
  return y

/-- For agreements without specific allocation, the regulatory allocation
under §1.467-1(c)(2)(ii)(B) feeds the nonconstant calculation. -/
def rentBasis (x : RentAgreement) : Accounts.Rental :=
  let constant := disqualified467 x
  let schedule := (rentSchedule x).getD (0,0)
  let v := x.lessorDispositionInTerm
  ⟨x.tangible,x.calendarPayment.any (fun a => a.1+1 < a.2),
   x.increases || x.regulatoryPrepaidOrDecreasing,leaseTotal x,
   x.lesseeOrRelatedInterestLastTwoYears,x.regulatedTermWithoutIgnoredExtensionMonths,
   12*period467 x.recovery,constant,true,x.afrBP,x.allocatedOrProportionalRent,
   schedule.1,if constant then schedule.2 else x.annualInterest,
   (v.map availableRentGain).getD 0,(v.map understated).getD 0⟩
def validRent (x : RentAgreement) :=
  x.effectiveDateGroupingAndRegulationsVerified &&
  x.regulatedTermWithoutIgnoredExtensionMonths > 0 &&
  Accounts.regulated (rentBasis x) && (!disqualified467 x || (rentSchedule x).isSome)
def signedEstimate (ok : Bool) (n : Int) : EstimateLine := [clause ok False (.signedDollars n)]

def apportionedRent (x : RentAgreement) : List EstimateLine :=
  let r := rentBasis x
  let hit := validRent x
  let result := Accounts.accrued r
  let c := result.2.1
  let ordinary := hit && !c
  let constant := hit && c
  let sale := x.lessorDispositionInTerm
  let gain := sale.isSome && ordinary && longRent x
  let relief := sale.any DisposedLease.exceptedUnderRegulations
  let recover := gain && !relief
  let share := annuity467 x.published110SemiannualBP ((x.equalSemiannualPeriods.map EqualPeriods.cashAtClose).getD [])
  let exception := x.regulatoryNoAvoidance
  [signedEstimate hit result.2.2.1 ++
     missingEstimate (Accounts.regulated r && !hit) "Verify grouping, dates, allocation and the annual schedule.",
   baseLine hit (if c then r.constantThisYear else r.allocatedOrProportionalRent),
   signedEstimate hit r.interestOnOutstanding,
   taxUnless hit c "Use agreement or proportional rent.",
   baseLine ordinary x.allocatedOrProportionalRent,
   taxLine ordinary "Account for post-period payments at present value.",
   baseLine constant r.constantThisYear, taxLine constant "Apply level rental accrual.",
   taxLine (disqualified467 x && hit) "Disqualified leaseback or long-term agreement.",
   taxLine (!x.expressAllocation) "Test unallocated rents, including the regulatory allocation to payment periods.",
   taxLine (hit && c) "Disqualified under the Commissioner's determination.",
   taxLine (longRent x) "Leaseback or term exceeds 75% of the recovery period.",
   taxUnless x.principalTaxPurpose exception "Tax avoidance purpose.",
   taxLine exception "Regulatory exclusion from disqualification.",
   taxLine (exception && x.change == .index) "Price index.",
   taxLine (exception && x.change == .receipts) "Fixed percentage of receipts.",
   taxLine (exception && x.change == .holiday) "Reasonable rent holiday.",
   taxLine (exception && x.change == .thirdParty) "Unrelated third-party charges.",
   taxLine gain "Test recapture.",
   taxLine (hit && sale.isSome) "Lessor disposes of leased property during term.",
   taxLine (ordinary && longRent x) "Level rental accrual did not apply.",
   baseLine recover result.2.2.2 ++ taxLine recover "Recognize ordinary gain.",
   baseLine recover (min r.disposalUpperAfterOrdinary r.priorUnderstatement),
   baseLine gain r.priorUnderstatement,
   baseLine gain ((sale.map (fun v =>
     (if v.saleExchangeOrConversion then v.amountRealized else v.fairMarketValue) - v.adjustedBasis)).getD 0),
   baseLine gain ((sale.map ordinaryRoom).getD 0),
   baseLine gain r.priorUnderstatement,
   signedEstimate gain ((sale.map DisposedLease.priorIfConstant).getD 0),
   signedEstimate gain ((sale.map DisposedLease.priorIncluded).getD 0),
   taxLine (longRent x) "Apply the same duration or leaseback test.",
   taxLine gain "Disposition rules.",
   taxUnless gain relief "Test exceptions comparable to §§1245 and 1250.",
   taxLine (gain && relief && sale.any DisposedLease.transferredBasis) "Transferee succeeds to treatment.",
   baseLine recover result.2.2.2 ++ taxLine recover "Apply §§170(e) and 751(c) as for depreciation recapture.",
   taxLine (Accounts.regulated r) "Covered tangible-property rental agreement.",
   taxLine r.delayedPastFollowingYear "Rent payable after the next calendar year.",
   taxLine x.increases "Increasing rent.",
   taxUnless x.tangible (leaseTotal x ≤ 250000) "Above the small-agreement ceiling.",
   baseLine x.tangible x.groupedCash, baseLine x.tangible x.groupedOtherConsideration,
   taxLine x.effectiveDateGroupingAndRegulationsVerified "Combine related arrangements and apply §1274(c)(4)(C).",
   taxLine hit "Define level payment, term and rate.",
   shareLine (constant && x.equalSemiannualPeriods.isSome) share.1 share.2 ++
     taxLine constant "Match the present value of level period-end and contractual payments.",
   taxLine x.lesseeOrRelatedInterestLastTwoYears "Qualifying two-year leaseback.",
   numbers x.tangible (period467 x.recovery),
   taxLine x.outside168 "Classify as if §168 applied.",
   numbers hit x.published110SemiannualBP ++ taxLine hit "Published 110% AFR at signing, basis points compounded semiannually.",
   taxLine hit "Use §465(b)(3)(C) for related persons.",
   numbers hit x.excludedOptionalExtensionMonths,
   taxLine (hit && x.regulatoryPrepaidOrDecreasing) "Apply the comparable regulatory rules.",
   taxUnless x.comparableServicePayments x.compensationExclusion "Apply prescribed interest rules outside §§404, 404A and other exclusions.",
   taxLine hit "Account for contingent rents under the regulations."]

def caRentRows (x : RentAgreement) : List EstimateLine :=
  let ok := !x.stateOverride && validRent x
  let a := Accounts.accrued (rentBasis x)
  [taxUnless true x.stateOverride "California applies §467." ++
   signedEstimate ok a.2.2.1 ++ baseLine ok a.2.2.2]

/-- Lease signed in June 2024, covering July 2024 through June 2025.
Rev. Rul. 2024-12, table 1, short-term semiannual column.
https://www.irs.gov/pub/irs-drop/rr-24-12.pdf -/
def rentExample (found : Bool) : RentAgreement :=
  ⟨true,20240601,true,321671,0,none,true,false,true,12,0,.five,false,
   .other,false,true,found,true,506,557,221671,0,none,some ⟨[100000,221671],1,1⟩,
   none,false,false,false⟩

def firstPeriodSale : RentAgreement :=
  { rentExample false with
    allocatedOrProportionalRent := 0
    lessorDispositionInTerm := some ⟨true,420000,440000,376000,24000,160000,100000,false,false⟩ }

theorem annual_lease_accrual :
    rentSchedule (rentExample true) = some (160000,1671) ∧
    (Accounts.accrued (rentBasis (rentExample true))).2.2 = (161671,0) ∧
    (Accounts.accrued (rentBasis (rentExample false))).2.2 = (221671,0) ∧
    (Accounts.accrued (rentBasis firstPeriodSale)).2.2 = (0,20000) := by decide +kernel

theorem rent_and_recovery_thresholds :
    let z := { rentExample false with
      lesseeOrRelatedInterestLastTwoYears := false
      groupedCash := 250000
      regulatedTermWithoutIgnoredExtensionMonths := 45 }
    (validRent z,longRent z) = (false,false) ∧
    (validRent {z with groupedOtherConsideration := 1},
     longRent {z with regulatedTermWithoutIgnoredExtensionMonths := 46}) = (true,true) := by
  decide +kernel

theorem commissioner_needed (x : RentAgreement) (h : x.commissionerDisqualified = false) :
    disqualified467 x = false := by simp [disqualified467,h]

end TaxLaw.IncomeDeductionsLaw
