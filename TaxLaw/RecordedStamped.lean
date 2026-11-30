import TaxLaw.SingleRuleBinding
import TaxLaw.DirectoryDuties
import TaxLaw.DistributionStatus
import TaxLaw.ForfeitureClaims
import TaxLaw.HealthFundShares
import TaxLaw.RecoveredDistribution
import TaxLaw.StampCredit

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedStampedQuestion where
  | unpaidCA30005 («liabilityArose» : Bool)
  | saleCA30006 («titleOrPossession» : Bool) («consideration» : Bool) («exchangeOrBarter» : Bool)
  | useCA30009 («incidentToOwnership» : Bool) («saleOrLicensedDistributorRetentionForSale» : Bool)
  | personCA30010 («individual» : Bool) («groupListedLegalBodyOrActsAsUnit» : Bool) («stateOrPoliticalSubdivision» : Bool)
  | dealerCA30012 («engagedCaSale» : Bool) («distributorLicense» : Bool) («wholesaleLicense» : Bool)
  | unitCA30015 («retailUnit» : Bool) («containsSmallerPackages» : Bool)
  | basisCA30017 («paid» : Nat) («discount» : Nat) («allowance» : Nat)
  | importerCA30019 («purchasesForUSResale» : Bool) («foreignMade» : Bool) («intendedFirstUsSaleOrDistribution» : Bool)
  | presumedCA30109 («acquiredByDistributor» : Bool) («madeHereOrImported» : Bool) («noLongerHeld» : Bool) («rebutUntaxed» : Bool) («rebutDistribution» : Bool)
  | exemptionClaimCA30110 («toBoard» : Bool) («prescribedManner» : Bool)
  | supplementCA30125 («articlePurpose» : Bool) («supplements» : Bool) («qualifiedGovernmentLoan» : Bool) («pmiaRate» : Nat)
  | annualCA30126 («year» : Nat)
  | inventoryCA30129 («dealerOrDistributorPossessesOrControls» : Bool) («d» : Date) («seconds» : Nat)
  | amendCA30130 («purposeAligned» : Bool) («yesHouse» : Nat) («membersHouse» : Nat) («yesSenate» : Nat) («membersSenate» : Nat)
  | trustCA30131_3 («revenues» : Nat) («refunds» : Nat) («actualAdministrativeCosts» : Nat) («transfer130105» : Nat)
  | annualCA30131_5 («year» : Nat)
  | inventoryCA30131_6 («dealerOrDistributorPossessesOrControls» : Bool) («d» : Date) («seconds» : Nat)
  | paymentCA30161 («distribution» : Bool) («nonlicensedUse» : Bool) («authorizedException» : Bool)
  | machineCA30164 («regulatedActivity» : Bool) («authorizedByRules» : Bool)
  | alternativeCA30165 («particularType» : Bool) («boardRegulation» : Bool)
  | paidCA30166 («licensed» : Bool) («quantity» : Nat) («faceCents» : Nat) («deferred» : Bool)
  | marginCA30167 («approved» : Bool) («availableHere» : Bool) («authorizedTotalCents» : Nat) («usedTotal» : Nat) («authorizedHere» : Nat) («usedHere» : Nat)
  | signatoryCA30169 («orderAuthorizedInWriting» : Bool) («properWrittenRevocationDeliveredHere» : Bool)
  | maySuspendCA30170 («excess» : Bool) («overdue» : Bool) («impairedBond» : Bool) («agencyJeopardy» : Bool)
  | additionCA30171 («late» : Bool) («dueCents» : Nat) («modifiedMonthlyInterestOrFractionCents» : Nat)
  | determineCA30173 («due» : Date) («served» : Date) («unpaid» : Bool) («fraud» : Bool) («principal» : Nat) («additions» : Nat) («overpayments» : Nat)
  | unusedCA30176 («unusedFace» : Nat) («originalDiscount» : Nat)
  | damagedCA30177 («affixed» : Bool) («preUnfitUnsalableOrDestroyed» : Bool) («postUnfitOrUnsalable» : Bool) («creditedReturnOrReplacement» : Bool) («adequateRequiredProof» : Bool) («face» : Nat) («discount» : Nat)
  | exportPeriodCA30178_1 («exported» : Date)
  | exceptionCA30180 («stampPurchase» : Bool) («articleStart» : Nat) («sectionNum» : Nat)
  | documentationCA30431 («transporterRoad» : Bool) («unmarkedSticks» : Nat) («otherProductCents» : Nat) («inVehiclePermit» : Bool)
  | documentationCA30432 («transporterRoad» : Bool) («unmarkedSticks» : Nat) («otherProductCents» : Nat) («inVehicleCompleteDocuments» : Bool)
  | recoverCA30438 («directDay» : Option Date) («published» : Option Date) («verifiedFiled» : Option Date) («actionByBoard» : Bool)
  | findingCA30439 («erroneousOrUnlawful» : Bool) («denialDate» : Option Date)
  | suitCA30440 («denialMailed» : Date)
  | depositCA30441 («interested» : Bool) («daysAfterSeizure» : Nat) («boardFMVOffered» : Bool) («satisfiedCompliance» : Bool)
  deriving Repr, ToJson, FromJson

def recordedStampedPlan : RecordedStampedQuestion → Plan Finding
  | .unpaidCA30005 a0 =>
    let d : SourceReading.Decision Bool := Stamped.unpaid_30005.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30005",[[predicate d]]⟩
  | .saleCA30006 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.sale_30006.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30006",[[predicate d]]⟩
  | .useCA30009 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.use_30009.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30009",[[qualified d (a0) a1 rfl]]⟩
  | .personCA30010 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.person_30010.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30010",[[predicate d]]⟩
  | .dealerCA30012 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.dealer_30012.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30012",[[predicate d]]⟩
  | .unitCA30015 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.unit_30015.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30015",[[qualified d (a0) a1 rfl]]⟩
  | .basisCA30017 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Stamped.basis_30017.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30017",[[computed d]]⟩
  | .importerCA30019 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.importer_30019.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30019",[[predicate d]]⟩
  | .presumedCA30109 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := Stamped.presumed_30109.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"30109",[[computed d]]⟩
  | .exemptionClaimCA30110 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.exemptionClaim_30110.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30110",[[predicate d]]⟩
  | .supplementCA30125 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Option Nat) := Stamped.supplement_30125.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30125",[[computed d]]⟩
  | .annualCA30126 a0 =>
    let d : SourceReading.Decision (Date × Date × Date) := Stamped.annual_30126.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30126",[[computed d]]⟩
  | .inventoryCA30129 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.inventory_30129.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30129",[[predicate d]]⟩
  | .amendCA30130 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := Stamped.amend_30130.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"30130",[[predicate d]]⟩
  | .trustCA30131_3 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := Stamped.trust_30131_3.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30131.3",[[computed d]]⟩
  | .annualCA30131_5 a0 =>
    let d : SourceReading.Decision (Date × Date × Date) := Stamped.annual_30131_5.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30131.5",[[computed d]]⟩
  | .inventoryCA30131_6 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.inventory_30131_6.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30131.6",[[predicate d]]⟩
  | .paymentCA30161 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.payment_30161.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30161",[[predicate d]]⟩
  | .machineCA30164 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.machine_30164.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30164",[[qualified d (a0) a1 rfl]]⟩
  | .alternativeCA30165 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.alternative_30165.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30165",[[predicate d]]⟩
  | .paidCA30166 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Bool)) := Stamped.paid_30166.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30166",[[optional d]]⟩
  | .marginCA30167 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Nat := Stamped.margin_30167.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"30167",[[computed d]]⟩
  | .signatoryCA30169 a0 a1 =>
    let d : SourceReading.Decision Bool := Stamped.signatory_30169.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30169",[[qualified d (a0) a1 rfl]]⟩
  | .maySuspendCA30170 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Stamped.maySuspend_30170.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30170",[[predicate d]]⟩
  | .additionCA30171 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Stamped.addition_30171.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30171",[alternative d (a0) ((a1+5)/10+a2) (0) rfl]⟩
  | .determineCA30173 a0 a1 a2 a3 a4 a5 a6 =>
    let d : SourceReading.Decision (Option Nat) := Stamped.determine_30173.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6))
    ⟨"30173",[[optional d]]⟩
  | .unusedCA30176 a0 a1 =>
    let d : SourceReading.Decision Nat := Stamped.unused_30176.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30176",[[computed d]]⟩
  | .damagedCA30177 a0 a1 a2 a3 a4 a5 a6 =>
    let d : SourceReading.Decision Nat := Stamped.damaged_30177.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6))
    ⟨"30177",[alternative d (a0 && a4 && (a1 || (a2 && a3))) (a5-a6) (0) rfl]⟩
  | .exportPeriodCA30178_1 a0 =>
    let d : SourceReading.Decision Date := Stamped.exportPeriod_30178_1.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30178.1",[[computed d]]⟩
  | .exceptionCA30180 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Stamped.exception_30180.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"30180",[[predicate d]]⟩
  | .documentationCA30431 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := Stamped.documentation_30431.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30431",[[computed d]]⟩
  | .documentationCA30432 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := Stamped.documentation_30432.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30432",[[computed d]]⟩
  | .recoverCA30438 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Date × Bool × Bool)) := Stamped.recover_30438.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30438",[[optional d]]⟩
  | .findingCA30439 a0 a1 =>
    let d : SourceReading.Decision (Bool × Option Date) := Stamped.finding_30439.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"30439",[[computed d]]⟩
  | .suitCA30440 a0 =>
    let d : SourceReading.Decision (Date × String) := Stamped.suit_30440.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30440",[[computed d]]⟩
  | .depositCA30441 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := Stamped.deposit_30441.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"30441",[[predicate d]]⟩

def recordedStampedRule := readPlan recordedStampedPlan
theorem recordedStamped_cases (k : String) (x : RecordedStampedQuestion) (v : Judgments Finding) :
    resolve (recordedStampedRule k) x = some v ↔ permits (recordedStampedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
