import TaxLaw.FormerCitizenSourceRules

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open International (Departing ExitItems)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive DeferralCollateral where
  | acceptedBond | otherAccepted | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure LotDeferral where
  lotNumberFromZero : Nat
  addedTaxDueToMarkAlone : Nat
  collateral : DeferralCollateral
  treatyCollectionWaiver : Bool
  irrevocableElection : Bool
  originalDue : Date
  saleReturnOrPrescribedNonrecognitionDue : Option Date
  deathReturnDue : Option Date := none
  securityFailureBeyondCure : Option Date := none
  deriving Repr, ToJson, FromJson
structure DeferredCollection where
  dueOnLot : Nat
  shareNumerator : Nat
  shareDenominator : Nat
  interestFrom : Date
  paymentDue : Option Date
  deriving Repr, DecidableEq, ToJson
def lotDeferral (x : Departing) (p : LotDeferral) : Option DeferredCollection := do
  let a ← x.aggregateEligibleStock[p.lotNumberFromZero]?
  let total := International.gainTotal x.aggregateEligibleStock
  let gain := International.appreciated a
  let events := p.saleReturnOrPrescribedNonrecognitionDue.toList ++ p.deathReturnDue.toList ++ p.securityFailureBeyondCure.toList
  guard (International.covered25 x.test && total > 890000 && gain > 0 &&
    p.originalDue.valid && p.originalDue.stamp > x.valuationDate.stamp &&
    events.all (fun d => d.valid && d.stamp ≥ p.originalDue.stamp))
  -- The pro rata exclusion scales each positive gain by the same factor.
  let action : International.Delayed :=
    ⟨p.collateral != .none && p.treatyCollectionWaiver,p.irrevocableElection,
      p.addedTaxDueToMarkAlone,⟨gain,total⟩,p.originalDue.stamp,
      p.saleReturnOrPrescribedNonrecognitionDue.map Date.stamp,p.deathReturnDue.map Date.stamp,
      p.securityFailureBeyondCure.map Date.stamp⟩
  let charge ← International.pendingTax action
  return ⟨charge.1,gain,total,p.originalDue,events.find? (fun d => some d.stamp == charge.2.2)⟩

inductive CompensationExitKind where
  | plan219g5 | foreignPlan | otherDeferred | untaxedProperty83
  deriving Repr, DecidableEq, ToJson, FromJson
inductive DesignatedAccount where
  | iraExceptSEPAndSIMPLE | tuition529 | able | coverdell | healthSavings | archerMSA
  deriving Repr, ToJson, FromJson
structure ExitEvents where
  facts : Departing
  kind : CompensationExitKind
  foreignPayorElectsUSStatus : Bool
  -- Enter compensation before exempt foreign services. The legacy
  -- engine takes net amounts. All lot bases follow any §684 gain.
  exemptForeignServicePresent : Nat
  exemptForeignServiceWhenPaid : Nat
  specified : DesignatedAccount
  taxablePortionOfFullAccount : Nat
  propertyTransfer684Gain : Nat
  otherAcceleratedTaxes : Nat
  deferredLot : Option LotDeferral := none
  classificationsAndExpatriationTaxAllocationVerified : Bool
  deriving Repr, ToJson, FromJson
def departureAfterServices (x : ExitEvents) : Departing :=
  let d := x.facts.compensation
  let payload := {d with
    presentValueOrVestingInclusion := d.presentValueOrVestingInclusion-x.exemptForeignServicePresent,
    laterTaxablePayment := d.laterTaxablePayment-x.exemptForeignServiceWhenPaid}
  {x.facts with compensation := payload}
structure TaxAtDeparture where
  realized : ExitItems
  collection : Option DeferredCollection
  taxableOnAccount : Nat
  gain684BeforeDeemedSale : Nat
  amountOfTaxesAccelerated : Nat
  deriving Repr, DecidableEq, ToJson
def taxOnExit (x : ExitEvents) : Option TaxAtDeparture := do
  let d := x.facts.compensation
  guard (x.classificationsAndExpatriationTaxAllocationVerified &&
    d.specialUnvestedRights == (x.kind == .untaxedProperty83) &&
    (!x.foreignPayorElectsUSStatus || d.eligiblePayor) &&
    x.exemptForeignServicePresent ≤ d.presentValueOrVestingInclusion &&
    x.exemptForeignServiceWhenPaid ≤ d.laterTaxablePayment &&
    x.taxablePortionOfFullAccount ≤ x.facts.eligibleCashDeferredAccount)
  let q := departureAfterServices x
  let e ← (International.lossYear q).toOption
  let delayed := x.deferredLot.bind (lotDeferral q)
  guard (x.deferredLot.isNone || delayed.isSome)
  return ⟨e,delayed,if e.covered then x.taxablePortionOfFullAccount else 0,
     x.propertyTransfer684Gain,if e.covered then x.otherAcceleratedTaxes else 0⟩
def formerAndGiftsRule (k : String) (q : ExitEvents) : Option (Resolution TaxAtDeparture) :=
  if ["US:877","US:877A","US:6039G","US:2801"].contains k then
    (taxOnExit q).map (fun v => .onlyWhen true v v) else none
theorem formerAndGifts_cases (k : String) (q : ExitEvents) (v : TaxAtDeparture) :
    resolve (formerAndGiftsRule k) q = some v ↔ permits (formerAndGiftsRule k) q v :=
  prescribed_effect _ _ _
def exitCollection : LotDeferral :=
  ⟨0,50000,.acceptedBond,true,true,⟨2026,4,15⟩,some ⟨2028,4,18⟩,none,some ⟨2026,8,31⟩⟩
def departingInvestor (again : Bool) : ExitEvents :=
  ⟨International.relinquish false true again,.plan219g5,false,9000,1000,.iraExceptSEPAndSIMPLE,
   47000,0,0,some exitCollection,true⟩
def returnedIncomeTests (again : Bool) :=
  (taxOnExit (departingInvestor again)).map (fun r =>
    (r.realized.gainsAfterExclusionBeforeLossLimits,r.realized.laterCompensationHoldCents,r.realized.laterTrustHoldCents,r.realized.recipient708Cents))
theorem security_ends_deferral_early :
    (taxOnExit (departingInvestor false)).bind (·.collection) =
      some ⟨37500,900000,1200000,⟨2026,4,15⟩,some ⟨2026,8,31⟩⟩ ∧
    lotDeferral (International.relinquish false true) {exitCollection with lotNumberFromZero := 2} = none :=
  by constructor <;> decide +kernel
theorem later_us_taxation_preserves_the_mark :
    returnedIncomeTests false = some (290000,300000,900000,3500000) ∧
    returnedIncomeTests true = some (290000,0,0,0) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
