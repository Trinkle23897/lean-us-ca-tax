import TaxLaw.CompanyBusinessTests
import TaxLaw.DeferredPublicPay

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts California

inductive PublicPayDay where
  | retirementWindow | severance | regulatoryEmergency | lifetimeInvestment | longTermCare
  | inactiveBalance | other | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PublicCompensation where
  | regular | ineligibleUnderParagraphB | church | leaveOrSeverance | nonelectiveNonemployee
  | volunteer (fireMedicalOrAmbulance : Bool) (limitedCompensation : Bool) (largestActuarialValueOrAccrual : Nat)
  | schoolEarly (associationRatherThanLEA : Bool) (qualifiedAndCoordinated : Bool) (otherwiseAllowed : Nat)
  | protected401a | annuity403 | property83 | trust402b | excess415m
  | schoolRetention (associationRatherThanLEA : Bool) (qualified : Bool) (rewardRatherThanRetain : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

structure Payable457 where
  day : Date
  born : Date
  trigger : PublicPayDay
  lifetimeInvestmentUnavailableOn : Option Date
  qualifyingAnnuityOrDistribution : Bool
  satisfies401a39 : Bool
  writtenEmergencyCertification : Bool
  regulatoryEmergencyWithoutAlternativeAndNecessaryAmount : Bool
  noActualContraryKnowledge : Bool
  totalNonrolloverBalance : Nat
  monthsSinceLastDeferral : Nat
  priorSmallDistribution : Bool
  timelySingleFurtherElection : Bool
  amountPaidPretax : Nat
  otherwiseAvailablePretax : Nat
  availableSolelyBySmallDistributionOrElection : Bool
  amountTransferredToOtherEligible457 : Nat
  governmentalDirectOrQualifyingRollover : Nat
  rolloverToEligiblePlanTimelyInPermittedProperty : Bool
  directToPublicDBServicePurchaseOrRepayment : Nat
  purchaseRatherThanRepayment : Bool
  taxableQualifiedPlanOrigin : Nat
  excludible402lPublicSafetyPremium : Nat
  deriving Repr, ToJson, FromJson

structure HousingOf457Assets where
  governmentalExclusiveTrustOrEquivalent : Bool
  entirePlanRemainsEmployersPropertySubjectToCreditors : Bool
  minimumDistributionsMet : Bool
  eligibleTrusteeTransferRights : Bool
  militaryDeathBenefits : Bool
  federalAdministrationNotice : Option Date
  firstPlanYearBeginningOver180DaysAfterNotice : Option Date
  timelyCorrected : Bool
  deriving Repr, ToJson, FromJson

structure PublicDeferralRecord where
  participant : Participant457
  payment : Payable457
  funding : HousingOf457Assets
  compensation : PublicCompensation
  otherPlanDeferrals : Nat
  effective457e18TransitionReliefEstablished : Bool
  ineligibleDeferralFirstVested : Option Nat
  presentValueDeferredNetOfPriorInclusion : Nat
  paymentAndExceptionsVerifiedDisjoint : Bool
  deriving Repr, ToJson, FromJson

def publicCatchupLimit (q : PublicDeferralRecord) :=
  let m := maximum q.participant
  if q.effective457e18TransitionReliefEstablished then m.largerLimit else m.chosenRothSupportedLimit

def qualifiesSmallPayment (d : Payable457) :=
  d.totalNonrolloverBalance ≤ 7000 && d.monthsSinceLastDeferral ≥ 24 && !d.priorSmallDistribution

def hasPensionPayoutGround (gov : Bool) (d : Payable457) : Bool :=
  match d.trigger with
  | .retirementWindow => (ISO.afterMonths d.born (if gov then 714 else 846)).year ≤ d.day.year
  | .severance => true
  | .regulatoryEmergency => d.regulatoryEmergencyWithoutAlternativeAndNecessaryAmount ||
      (gov && d.writtenEmergencyCertification && d.noActualContraryKnowledge)
  | .lifetimeInvestment => gov && d.qualifyingAnnuityOrDistribution &&
      d.lifetimeInvestmentUnavailableOn.any (fun stop => stop.valid && Home.ordinal stop ≤ Home.ordinal d.day + 90)
  | .longTermCare => d.satisfies401a39 && d.day.stamp ≥ 20251230
  | .inactiveBalance => qualifiesSmallPayment d
  | .other => false
  | .none => d.amountPaidPretax == 0 && d.otherwiseAvailablePretax == 0

def survivesNotice (q : PublicDeferralRecord) : Option Bool := do
  let f := q.funding
  if !q.participant.governmental || f.federalAdministrationNotice.isNone then return true
  let a ← f.federalAdministrationNotice
  let b ← f.firstPlanYearBeginningOver180DaysAfterNotice
  guard (a.valid && b.valid && Home.ordinal b > Home.ordinal a+180)
  return f.timelyCorrected || q.payment.day.stamp < b.stamp

def qualifiedPublicSaving (q : PublicDeferralRecord) : Bool :=
  let p := q.participant
  let f := q.funding
  q.compensation == .regular && properPlan p && survivesNotice q == some true &&
    f.minimumDistributionsMet &&
    (if p.governmental then f.governmentalExclusiveTrustOrEquivalent && f.eligibleTrusteeTransferRights &&
       f.militaryDeathBenefits else f.entirePlanRemainsEmployersPropertySubjectToCreditors) &&
    p.selectedRoth+p.pretax+q.otherPlanDeferrals ≤ publicCatchupLimit q

def publicDeferralIncome (q : PublicDeferralRecord) : Option Nat := do
  let d := q.payment
  let gov := q.participant.governmental
  guard (qualifiedPublicSaving q && d.day.valid2025 && d.born.valid && d.born.stamp ≤ d.day.stamp &&
    hasPensionPayoutGround gov d && q.paymentAndExceptionsVerifiedDisjoint)
  let ignore := d.availableSolelyBySmallDistributionOrElection &&
    (qualifiesSmallPayment d || d.timelySingleFurtherElection)
  let available := if ignore then 0 else d.otherwiseAvailablePretax
  let publicOnly := d.governmentalDirectOrQualifyingRollover+d.directToPublicDBServicePurchaseOrRepayment+
    d.excludible402lPublicSafetyPremium
  guard ((publicOnly == 0 || gov) && (d.governmentalDirectOrQualifyingRollover == 0 ||
    d.rolloverToEligiblePlanTimelyInPermittedProperty) && d.excludible402lPublicSafetyPremium ≤ 3000)
  let excluded := d.amountTransferredToOtherEligible457+publicOnly
  guard (excluded ≤ d.amountPaidPretax)
  let n := distributed457 gov (d.amountPaidPretax-excluded) available
  guard (d.taxableQualifiedPlanOrigin ≤ n)
  return n

def publicDeferralTimingRows (q : PublicDeferralRecord) : List Finding :=
  let p := q.participant
  let f := q.funding
  let d := q.payment
  let gov := p.governmental
  let ok := qualifiedPublicSaving q
  let n := publicDeferralIncome q
  let small := qualifiesSmallPayment d
  let trigger := fun (k : PublicPayDay) => n.isSome && d.trigger == k
  let emergency := trigger .regulatoryEmergency
  let property := instructionIf (!gov && f.entirePlanRemainsEmployersPropertySubjectToCreditors)
  let limits := instructionIf ok
  [optionalAmount n ++ reviewIf (n.isNone && q.compensation == .regular) "Resolve funding, deferrals, compensation, disjoint eligible transfers, basis, availability and payment timing.",
   amountIf (gov && n.isSome) d.amountPaidPretax,
   amountIf (!gov && n.isSome) (n.getD 0),
   amountIf n.isSome d.taxableQualifiedPlanOrigin ++ limits "Test §72(t)(9) for accumulated qualified-plan rollover money.",
   amountIf (gov && n.isSome) d.excludible402lPublicSafetyPremium,
   limits "Eligible deferred compensation plan.",
   instructionIf p.serviceAndAdministrationQualify "Plan limited to individuals performing service.",
   amountIf ok (general457 p),
   amountIf true 23500,
   amountIf true p.includibleCompensation,
   amountIf p.finalThreeBeforeNormalAndPlanAllows (special457 p),
   amountIf p.finalThreeBeforeNormalAndPlanAllows 47000,
   amountIf p.finalThreeBeforeNormalAndPlanAllows (general457 p+p.substantiatedUnusedCapacity),
   amountIf p.finalThreeBeforeNormalAndPlanAllows (general457 p),
   amountIf p.finalThreeBeforeNormalAndPlanAllows p.substantiatedUnusedCapacity,
   limits "Advance deferral agreement.",
   instructionIf (gov && p.agreedBeforeAvailable) "Agreed before availability.",
   instructionIf (!gov && p.agreedBeforeMonth) "Agreed before calendar month.",
   limits "Distribution restrictions.",
   property "Apply non-government funding rule.",
   property "Cover deferred compensation.",
   property "Include acquired property and rights.",
   property "Include attributable income.",
   property "Employer owns without use restrictions subject to general creditors until availability.",
   optionalDate f.firstPlanYearBeginningOver180DaysAfterNotice ++ instructionIf (survivesNotice q == some false) "Uncorrected inconsistency bars eligibility." ++ instructionIf gov "Qualified student loan matching alone permitted.",
   amountIf true (publicCatchupLimit q) ++ amountIf true (p.selectedRoth+p.pretax+q.otherPlanDeferrals),
   limits "Apply minimum distribution and availability rules.",
   instructionIf n.isSome "Payout conditions met.",
   countIf (trigger .retirementWindow) (ISO.afterMonths d.born (if gov then 714 else 846)).year,
   instructionIf (trigger .severance) "Employment ended.",
   instructionIf emergency "Regulatory unforeseeable emergency.",
   optionalDate (d.lifetimeInvestmentUnavailableOn.filter (fun _ => trigger .lifetimeInvestment)),
   dateIf (trigger .longTermCare) d.day,
   instructionIf f.minimumDistributionsMet "Required distribution provisions met.",
   instructionIf (gov && f.eligibleTrusteeTransferRights) "Provide direct rollover rights.",
   instructionIf (trigger .lifetimeInvestment) "Qualified distribution or distribution annuity.",
   amountIf (gov && n.isSome) d.governmentalDirectOrQualifyingRollover,
   limits "§401(a)(9) minimum distributions.",
   instructionIf (gov && small) "Small inactive balance distribution alone permitted.",
   instructionIf (gov && emergency && d.writtenEmergencyCertification && d.noActualContraryKnowledge) "May rely on written certification subject to regulations and contrary knowledge.",
   instructionIf emergency "Emergency of authorized type.",
   instructionIf emergency "Distribution limited to need.",
   instructionIf emergency "No reasonably available alternative. Apply regulatory correction procedures."]
end TaxLaw.CorporateEarningsLaw
