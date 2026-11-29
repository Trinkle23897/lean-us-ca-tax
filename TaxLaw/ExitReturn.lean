import TaxLaw.MarkedExit
namespace TaxLaw.International
open Lean SourceReading
open California (Date)

inductive Recipient708 where
  | americanCitizenOrDomiciled | domesticOrElectingTrust | notYetSubject
  deriving Repr, ToJson, FromJson, DecidableEq
structure Transfer708 where
  beneficiary : Recipient708
  fromCoveredPersonAtGiftOrDeath : Bool
  valueReceivedAttributable : Nat
  onTimelyFederalGiftOrEstateReturnAsRequired : Bool
  qualifiedMaritalOrCharity : Nat
  relevantForeignTaxPaidAndProved : Nat
  deriving Repr, ToJson, FromJson
def received708 (v : Transfer708) :=
  if v.beneficiary == .notYetSubject || !v.fromCoveredPersonAtGiftOrDeath ||
    v.onTimelyFederalGiftOrEstateReturnAsRequired then 0
  else v.valueReceivedAttributable - v.qualifiedMaritalOrCharity
def annual708 (sameRecipient : List Transfer708) :=
  let taxable := (sameRecipient.map received708).sum-19000
  let taxPaid := (sameRecipient.map (fun x =>
        if received708 x == 0 then 0 else x.relevantForeignTaxPaidAndProved)).sum
  (taxable,taxable*40-100*taxPaid)
def transferAfterExit : Article "US:2801" :=
  ⟨direct (fun x : Bool × List Transfer708 => x.1) (fun x => annual708 x.2)⟩
theorem one_exclusion (x y : Transfer708) :
    (annual708 [x,y]).1 = received708 x+received708 y-19000 := by
  have a : ([x,y].map received708).sum = received708 x + received708 y := by simp
  exact congrArg (fun n : Nat => n-19000) a

structure Departing where
  test : ExitTest
  valuationDate : Date
  aggregateEligibleStock : List GainLot
  eligibleCashDeferredAccount : Nat
  compensation : DeferredAtExit
  trust : TrustPaid
  taxableAgainAtDistributionOrGift : Bool
  statement : Statement8854
  singleRecipientDirectGiftIn2025 : Transfer708
  factsAndDatesCompleteNoInterveningChanges : Bool
  deriving Repr, ToJson, FromJson
structure ExitItems where
  statusLoss : Option Date
  specialDualOrMinor : Bool
  covered : Bool
  grossDeemedGains : Nat
  excludedGains : Nat
  sharesWithExactFractions : List Deemed
  gainsAfterExclusionBeforeLossLimits : Int
  deemedAccountPayment : Nat
  deemedFullyVested : Bool
  currentCompensation : Nat
  laterCompensationHoldCents : Nat
  laterTrustHoldCents : Nat
  recognizedByTrust : Nat
  statementPenalty : Nat
  netCoveredGift : Nat
  recipient708Cents : Nat
  deriving DecidableEq, Repr, ToJson
def exitItems (x : Departing) : ExitItems :=
  let v := x.test
  let tax := covered25 v
  let atDistribution := coveredPeriod v x.taxableAgainAtDistributionOrGift
  let lots := if tax then x.aggregateEligibleStock else []
  let gains := gainTotal lots
  let excluded := min 890000 gains
  let recognized := (lots.map changeAtExit).sum-excluded
  let (vest,current,future) := if tax then exitCompensation atDistribution x.compensation else (false,0,0)
  let (held,recognizedTrust) := trustAtExit atDistribution x.trust
  let (gift,transfer) := annual708 [{x.singleRecipientDirectGiftIn2025 with
    fromCoveredPersonAtGiftOrDeath := atDistribution && x.singleRecipientDirectGiftIn2025.fromCoveredPersonAtGiftOrDeath}]
  ⟨expatriation v.how,carveout v,tax,gains,excluded,marked lots,recognized,
    if tax then x.eligibleCashDeferredAccount else 0,vest,current,future,held,recognizedTrust,
    if exited25 v then failure8854 x.statement else 0,gift,transfer⟩
def onTermination : Article "US:877A" :=
  ⟨direct (fun x : Departing => validExit x.test && exited25 x.test) exitItems⟩
def lossYear (v : Departing) : Except String ExitItems := do
  let x := v.test
  if !validExit x || !v.factsAndDatesCompleteNoInterveningChanges ||
     !v.valuationDate.valid2025 ||
     (expatriation x.how).any (fun d => !d.valid2025 || d != California.Statute.tomorrow v.valuationDate) ||
     (exited25 x && !v.statement.dueForYear) ||
     v.trust.amountTaxableToUSOwner > v.trust.valueOfProperty ||
     v.singleRecipientDirectGiftIn2025.qualifiedMaritalOrCharity >
        v.singleRecipientDirectGiftIn2025.valueReceivedAttributable then
    throw "Verify 8854 expatriation, adjusted basis, prior-day stock classification, each later withholding and one direct covered gift. Amounts must exclude qualifying foreign service, and dates must all fall under the 2025 rules. Tax basis items only, not a dual-status return."
  return exitItems v
def relinquish (dual certified : Bool) (returned := false) : Departing :=
  ⟨citizenLoss dual certified, ⟨2025,6,2⟩,
    [⟨100000,0,false,1000000,true⟩,⟨50000,0,false,350000,false⟩,
     ⟨80000,0,false,60000,true⟩],50000,⟨true,true,true,false,90000,11000⟩,
     ⟨true,30000,50000,49000⟩,returned,⟨true,true,false⟩,
     ⟨.americanCitizenOrDomiciled,true,119000,false,0,5000⟩,true⟩
def permanent (years : Nat) : Departing :=
  let x := relinquish false true
  {x with test := {x.test with how := .noncitizen ⟨2025,6,3⟩ years 1}}
theorem one_more_permit :
    (exitItems (permanent 8)).covered = false ∧
    (exitItems (permanent 9)).gainsAfterExclusionBeforeLossLimits = 290000 ∧
    (exitItems (relinquish true false)).recipient708Cents = 3500000 := by decide +kernel
end TaxLaw.International
