import TaxLaw.FloatingSaleTrigger

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OwnershipAsset where
  | ric | reit | sCorporation | partnership | trust | trustFund | pfic | remic
  | debt | corporateShare | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OwnershipPosition where
  | swap (receivesYield paysDecline : Bool)
  | acquireForward | matchingCallAndPut | regulatoryEquivalent | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Recompute each prior year's return on its deemed accrual at
    the closing-day AFR. Supply the resulting tax difference and
    interest periods through the unextended closing-return due date. -/
structure AdditionalYearTax where
  taxYear : Nat
  additionalCents : Nat
  interestPeriods : List Reciprocal.Span
  deriving Repr, ToJson, FromJson

def interestOnPriorTax (p : AdditionalYearTax) :=
  Reciprocal.interestCents p.additionalCents p.interestPeriods

structure AcquisitionRight where
  opened : California.Date
  closed : California.Date
  asset : OwnershipAsset
  debtOrShareCoveredByRule : Bool := false
  position : OwnershipPosition
  excludedByRule : Bool := false
  allPartsMarked : Bool := false
  otherwiseLongGain : Nat
  underlyingNetLongGainProved : Option Nat
  specialUnderlyingRate : Bool := false
  takesDelivery : Bool := false
  priorInterest : List AdditionalYearTax := []
  netGainsPriorAllocationsAndPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson

def passThroughAsset (x : AcquisitionRight) :=
  ![OwnershipAsset.debt,.corporateShare,.other].contains x.asset

def economicLong (x : AcquisitionRight) :=
  match x.position with
  | .swap yieldPayment decline => yieldPayment && decline
  | .other => false
  | _ => !x.excludedByRule

def syntheticTerms (x : AcquisitionRight) : Markets.Synthetic :=
  let included := passThroughAsset x || (x.asset != .other && x.debtOrShareCoveredByRule)
  ⟨included,economicLong x && !x.excludedByRule,x.allPartsMarked,x.otherwiseLongGain,
    x.underlyingNetLongGainProved,x.takesDelivery,0⟩

def syntheticallyOwned (x : AcquisitionRight) : Option Markets.DeemedOwner := do
  let t := syntheticTerms x
  guard (x.netGainsPriorAllocationsAndPeriodsVerified && Markets.possible x.opened x.closed &&
    x.closed.valid2025 && Markets.applies1260 t)
  if Markets.excessReturn t == 0 then return Markets.simulate t
  let amounts := x.priorInterest
  guard (amounts.length == x.closed.year-x.opened.year &&
    (amounts.map (·.taxYear)).eraseDups.length == amounts.length &&
    amounts.all (fun p => p.taxYear ≥ x.opened.year && p.taxYear < x.closed.year &&
      (!p.interestPeriods.isEmpty || p.additionalCents == 0) &&
      p.interestPeriods.all (fun s => s.days ≤ 366 && s.annualBP ≤ 10000)))
  let interest := ((amounts.map interestOnPriorTax).sum+50)/100
  return Markets.simulate {t with priorYearsUnderpaymentInterest := interest}

def syntheticPosting (v : Markets.DeemedOwner) : Markets.Entry :=
  {ordinary := v.currentOrdinary,capital := ⟨0,v.currentUnderlyingRateLong⟩}

def syntheticRows (x : AcquisitionRight) : TradeRows :=
  let result := syntheticallyOwned x
  let terms := syntheticTerms x
  let r := result.getD ⟨0,0,0,0⟩
  let ok := result.isSome
  let interest := ok && r.currentOrdinary>0
  let a := x.asset
  let p := x.position
  let (swap,yields,pays) := match p with | .swap y c => (true,y,c) | _ => (false,false,false)
  let pass := passThroughAsset x
  let reg := terms.qualifyingFinancialAsset && !pass
  let instrument := terms.longSwapForwardComparableCallPutOrPrescribed
  [[impactIf ok (syntheticPosting r),
    checkIf (Markets.applies1260 terms && !ok) "Verify long gain, underlying evidence and each year's deemed tax and interest"],
   [valueIf ok r.currentOrdinary],[valueIf ok r.currentUnderlyingRateLong,
    checkIf (ok && x.specialUnderlyingRate) "Use the actual rates applicable to the underlying gain"],
   [valueIf interest r.additionalInterestOutsideAMT,
    traceIf interest "Include charge in the calculation of any allowable interest deduction"],
   [countIf interest x.priorInterest.length,
    traceIf interest "Apply §6601 through unextended due date of the closing year's return"],
   [dateIf interest x.closed,traceIf interest "Semiannual closing-day AFR for actual term"],
   [traceIf interest "Separate additional charge"],
   [traceIf interest "Exclude charge when testing credits"],[traceIf interest "Exclude charge when computing §55"],
   [traceIf terms.qualifyingFinancialAsset "Qualifying asset"],[traceIf terms.qualifyingFinancialAsset "Financial asset"],
   [traceIf pass "Equity in pass-through"],[traceIf reg "Covered by regulations"],
   [traceIf (reg && a == .debt) "Debt"],[traceIf (reg && a == .corporateShare) "Other corporate stock"],
   [traceIf pass "Listed pass-through type"],
   [traceIf (a == .ric) "RIC"],[traceIf (a == .reit) "REIT"],[traceIf (a == .sCorporation) "S corporation"],
   [traceIf (a == .partnership) "Partnership"],[traceIf (a == .trust) "Trust"],
   [traceIf (a == .trustFund) "Common trust fund"],[traceIf (a == .pfic) "PFIC ignoring §1297(d)"],
   [traceIf (a == .remic) "REMIC"],[traceIf instrument "Ownership exposure"],[dateIf instrument x.opened],
   [traceIf (swap && instrument) "Long notional contract"],[traceIf (p == .acquireForward) "Acquire by future or forward"],
   [traceIf (p == .matchingCallAndPut) "Long call and short put with substantially equal strike and maturity"],
   [traceIf (p == .regulatoryEquivalent) "Prescribed equivalent position"],
   [traceIf x.allPartsMarked "Full mark exception"],
   [traceIf (swap && yields && pays) "Long position"],[traceIf yields "Receive substantially all yield"],
   [traceIf pays "Pay substantially all decline"],[traceIf (p == .acquireForward) "Future asset or value credit"],
   [valueIf ok (x.underlyingNetLongGainProved.getD 0)],
   [dateIf ok x.opened,dateIf ok x.closed],[traceIf ok "Only gains and losses of hypothetical ownership"],
   [valueIf (ok && x.underlyingNetLongGainProved.isNone) 0],
   [valueIf (ok && x.takesDelivery) r.alreadyAccountedOnDelivery,
    traceIf (ok && x.takesDelivery) "Reduce subsequent gain by current deemed-sale income"],
   [traceIf instrument "Apply implementing regulations"],[traceIf x.allPartsMarked "Authorized mark treatment"],
   [traceIf x.excludedByRule "Regulatory exception including insufficient economic return"]]

def longIndex (delivery : Bool) : AcquisitionRight :=
  {opened := ⟨2024,1,1⟩,closed := ⟨2025,6,15⟩,asset := .ric,position := .acquireForward,
   otherwiseLongGain := 20000,underlyingNetLongGainProved := some 10000,takesDelivery := delivery,
   priorInterest := [⟨2024,0,[]⟩],netGainsPriorAllocationsAndPeriodsVerified := true}

theorem synthetic_proof_and_delivery :
    syntheticallyOwned (longIndex true) = some ⟨10000,0,10000,0⟩ ∧
    syntheticallyOwned {longIndex false with underlyingNetLongGainProved := none} = some ⟨20000,0,0,0⟩ ∧
    syntheticallyOwned {longIndex true with allPartsMarked := true} = none := by decide +kernel

def underpaymentForOwnership : AdditionalYearTax :=
  ⟨2024,200000,[⟨350,700,false⟩,⟨15,600,false⟩]⟩

theorem synthetic_interest_to_closing_due :
    interestOnPriorTax underpaymentForOwnership = 14412 ∧
    syntheticallyOwned {longIndex false with priorInterest := [underpaymentForOwnership]} =
      some ⟨10000,10000,0,144⟩ := by decide +kernel

inductive SyntheticTransactions where
  | returnForTime (facts : ConversionInvestment)
  | lockedGain (facts : PositionedSale)
  | longExposure (facts : AcquisitionRight)
  deriving Repr, ToJson, FromJson

def syntheticResultsPlan : SyntheticTransactions → Plan TradeEffect
  | .returnForTime x => ⟨"US:1258",conversionInvestmentRows x⟩
  | .lockedGain x => ⟨"US:1259",forwardSaleRows x⟩
  | .longExposure x => ⟨"US:1260",syntheticRows x⟩

abbrev syntheticResultsRule := readPlan syntheticResultsPlan
theorem syntheticResults_cases (k : String) (x : SyntheticTransactions) (v : Judgments TradeEffect) :
    resolve (syntheticResultsRule k) x = some v ↔ permits (syntheticResultsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
