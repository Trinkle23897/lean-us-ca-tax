import TaxLaw.SegregatedInsuranceFund

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

structure GuaranteedContract where
  kind : SeparateContract
  notVariable817 : Bool
  distinctPortion : Bool
  stateSegregatedAndMarketValued : Bool
  reservesAtMarket : Bool
  surrenderValueOrFund : Bool
  assetHeldInAccountByLifeCarrier : Bool
  adjustedBasis : Nat
  lastBusinessDayValueIfHeld : Option Nat
  actualSale : Option Nat
  deriving Repr, FromJson, ToJson

def marketPolicy (x : GuaranteedContract) : Insurers.Guaranteed :=
  let eligible := [SeparateContract.annuity,.life,.otherPension].contains x.kind
  ⟨x.notVariable817,x.stateSegregatedAndMarketValued,eligible,x.reservesAtMarket,x.surrenderValueOrFund,
    x.adjustedBasis,x.lastBusinessDayValueIfHeld.getD x.adjustedBasis⟩
def markedBasis (x : GuaranteedContract) := (Insurers.repriced (marketPolicy x)).2
def markedResult (x : GuaranteedContract) := (Insurers.repriced (marketPolicy x)).1
def laterRealization (x : GuaranteedContract) (sale : Nat) : Int := (sale : Int)-markedBasis x
theorem annual_mark_counted_once (x : GuaranteedContract) (sale : Nat) :
    laterRealization x sale + markedResult x = (sale : Int) - x.adjustedBasis := by
  simp only [laterRealization,markedBasis,markedResult,Insurers.repriced,marketPolicy]
  omega
def guaranteedRows (x : GuaranteedContract) : List Finding :=
  let ok := Insurers.guaranteed (marketPolicy x)
  let segregated := ok && x.assetHeldInAccountByLifeCarrier
  let mark := segregated && x.lastBusinessDayValueIfHeld.isSome
  let say := instructionIf ok
  [say "Include the surrender adjustment under §807(e)(1)(A).",
   instructionIf segregated "Apply to this life insurer's segregated assets.",
   instructionIf segregated "Ordinary gain or loss.",amountIf mark x.adjustedBasis,
   amountIf mark (markedBasis x),balanceIf mark (markedResult x),
   balanceIf (segregated && x.actualSale.isSome) (laterRealization x (x.actualSale.getD 0)),
   instructionIf segregated "Asset in the modified guaranteed contract account.",
   say "Market-based rates qualify as assumed interest under §816.",
   say "Modified guaranteed contract outside §817.",say "State segregated, market-valued account.",
   say "Qualifying contract type.",instructionIf (ok && x.kind == .annuity) "Annuity.",
   instructionIf (ok && x.kind == .life) "Life policy.",
   instructionIf (ok && x.kind == .otherPension) "Noninsurance pension plan contract.",
   say "Market-valued annual statement reserves.",say "Surrender value or policyholder fund.",
   instructionIf (ok && x.distinctPortion) "Treat just this portion as a separate contract.",
   say "Secretary may prescribe regulations.",say "Check adjustment rules under §§72, 7702, 7702A and 807(e)(1)(B).",
   say "Verify annual reserve rates and any modification or waiver of §811(d).",
   say "Check limitations of ordinary treatment to assets constituting reserves.",
   say "Check transfers to or from the segregated account.",say "Apply implementation regulations."]
def guaranteedAnnuity : GuaranteedContract :=
  ⟨.annuity,true,false,true,true,true,true,80000,some 90000,some 85000⟩

structure LifeProperty where
  insuranceUse : Bool
  longDepreciableOrRealOutside1231Exclusions : Bool
  property1231b2 : Bool
  insuranceAnnuityOrInventory : Bool
  heldAt1958OrSubstitutedPeriodReaches1958 : Bool
  continuousLifeHolderThroughoutChain : Bool
  substitutedBasis : Bool
  fairValue1958 : Nat
  adjustedBasis1958 : Nat
  priorGainsWithoutRelief : Nat
  priorRecognized : Nat
  currentGainBeforeRelief : Nat
  deriving Repr, FromJson, ToJson
def reliefProperty (x : LifeProperty) :=
  !x.insuranceAnnuityOrInventory && x.heldAt1958OrSubstitutedPeriodReaches1958 &&
    x.continuousLifeHolderThroughoutChain && x.fairValue1958 > x.adjustedBasis1958
def available1958 (x : LifeProperty) :=
  let used := if x.substitutedBasis then x.priorGainsWithoutRelief - x.priorRecognized else 0
  if reliefProperty x then x.fairValue1958 - x.adjustedBasis1958 - used else 0
def taxable1958Gain (x : LifeProperty) := x.currentGainBeforeRelief - available1958 x
def pensionRows818 (kind : Insurers.PensionContract) (agencyObligation : Bool) : List Finding :=
  let one := fun (k : Insurers.PensionContract) => instructionIf (kind == k)
  let gov := kind == .governmentOrEligible457bOrSatisfyingObligation
  [instructionIf (Insurers.pension818 kind) "Pension plan contract.",
   one .trust401aAnd501aOrPredecessorAtEntry "Exempt qualifying trust at contract entry.",
   one .plan403aOrPredecessorAtEntry "Qualified plan at entry.",
   one .ownEmployeesPlanMeetsListed401a "Insurer's employee plan meets the listed §401(a) requirements for this year.",
   one .employerRetirementAnnuityListed "Retirement annuity through the qualifying charity or public employer.",
   one .iraTrustOrIndividualRetirementAnnuity "IRA trust or individual retirement annuity.",
   instructionIf gov "Qualifying government or eligible deferred compensation arrangement.",
   instructionIf (gov && !agencyObligation) "Purchased by the plan.",
   instructionIf (gov && agencyObligation) "Eligible governmental or exempt organization satisfies its plan obligation."]
structure SpecialLifeItems where
  contract : Insurers.PensionContract
  agencyObligation : Bool
  asset : LifeProperty
  supplemental : Bool
  election1504c2 : Bool
  consolidated1501 : Bool
  allocationElectionFiled : Option California.Date
  consentedRevocation : Bool
  rider101gOnly : Bool
  longTermCare7702B : Bool
  deriving Repr, FromJson, ToJson
def lifeSpecialRows (y : SpecialLifeItems) : List Finding :=
  let x := y.asset
  let real := x.insuranceUse && x.longDepreciableOrRealOutside1231Exclusions
  let old := reliefProperty x
  let substituted := old && x.substitutedBasis
  let election := y.allocationElectionFiled.any (fun d => d.valid && d.stamp ≤ 19850915)
  let active := election && !y.consentedRevocation
  let rider := y.rider101gOnly && !y.longTermCare7702B
  pensionRows818 y.contract y.agencyObligation ++
  [instructionIf true "Apply life insurer property definitions.",
   instructionIf (real || x.property1231b2) "Eligible §1231 property.",
   instructionIf real "Insurance-use real or depreciable property held more than one year.",
   instructionIf x.property1231b2 "Property under §1231(b)(2).",
   instructionIf x.insuranceUse "Insurance-use condition met for §1221(a)(2).",
   amountIf old (available1958 x),amountIf old (x.fairValue1958-x.adjustedBasis1958),
   instructionIf old "Continuous life insurer status.",amountIf true (taxable1958Gain x),
   instructionIf substituted "Apply substituted basis rules.",instructionIf substituted "Tack §1223 holding periods.",
   amountIf substituted x.fairValue1958 ++ amountIf substituted x.adjustedBasis1958,
   instructionIf substituted "Every owner in the tacked chain was a life insurer.",
   amountIf substituted (x.priorGainsWithoutRelief-x.priorRecognized),
   instructionIf substituted "Determine basis using full gain before relief.",
   amountIf x.insuranceAnnuityOrInventory 0,
   instructionIf y.supplemental "Include supplementary contracts.",
   instructionIf y.election1504c2 "Determine tentative LICTI from life members only.",
   instructionIf y.consolidated1501 "Test intermember dividends as if filing separately.",
   instructionIf (!active) "Policyholder dividends, reserve changes and claims lack definite allocation under §§861–863.",
   instructionIf active "Apply prescribed allocation to these items.",
   instructionIf election "Revocation requires consent.",
   instructionIf true "Reserve items under §807(c) are noninterest for subchapter N, part I.",
   instructionIf rider "Apply life policy treatment.",instructionIf rider "Include the accelerated benefit rider.",
   instructionIf y.rider101gOnly "Only §101(g) payments.",instructionIf y.longTermCare7702B "Long-term care rider exception."]
def transferredOldAsset : LifeProperty :=
  ⟨true,true,false,false,true,true,true,110000,30000,95000,45000,35000⟩
def specialLifeAsset : SpecialLifeItems :=
  ⟨.iraTrustOrIndividualRetirementAnnuity,false,transferredOldAsset,false,false,false,none,false,true,false⟩
theorem prior_relief_consumes_appreciation :
    available1958 transferredOldAsset = 30000 ∧ taxable1958Gain transferredOldAsset = 5000 ∧
    taxable1958Gain {transferredOldAsset with continuousLifeHolderThroughoutChain := false} = 35000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
