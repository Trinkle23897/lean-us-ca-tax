import TaxLaw.MarketEntries
import TaxLaw.ExemptMemberCategories
import TaxLaw.ServicesForPublicPurposes
import TaxLaw.CharityLobbyingElections
import TaxLaw.RevokedDesignations
import TaxLaw.ConditionsForCounseling
import TaxLaw.PublicSupportAndStatus

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PowerPayment where
  | eligibleMember | overheadNonmember | telephoneInterchange | qualifiedPole | directory | debtPrepay | fercTransmission | outsideDistribution | connectedDistribution | decommissioning | conversion | loadSale | indirectMember | election45J | grantEmergency | governmentGrant
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CommercialPolicy where
  | none | commercial | belowCost | incidentalHMO | churchProperty | churchEmployee | qualifyingGiftAnnuity | otherAnnuity
  deriving Repr, DecidableEq, ToJson, FromJson
structure MemberUtility where
  eligibleOrganization : Bool
  telephone : Bool
  electric : Bool
  recoveryYear : Nat
  baseMWh : Nat
  previouslySold : Nat
  eligibleSaleMWh : Nat
  memberMWh : List Nat
  cashflows : List (PowerPayment × Nat)
  deriving Repr, ToJson, FromJson

structure RiskPool where
  exclusiveAllowedRisksAndEducation : Bool
  charityMembersIncludingRemoval : Bool
  stateAuthority : Bool
  stateTaxExempt : Bool
  electedByMembers : Bool
  eligibilityNoticeAndPolicyCutoff : Bool
  startupFromOutside : Nat
  deriving Repr, ToJson, FromJson

structure ClinicRule where
  licensedOrDesignated : Bool
  proposedStrategyAdopted : Bool
  publicInput : Bool
  published : Bool
  writtenAidEligibilityBasisProcessCollectionsAndPublicity : Bool
  writtenEmergencyAccess : Bool
  amountsGenerallyBilled : Bool
  prohibitsGross : Bool
  reasonableEligibilityBeforeExtraordinaryCollection : Bool
  yearsAfterAssessment : Option Nat
  deriving Repr, ToJson, FromJson

structure TitleRestriction where
  eligibleOwner : Bool
  directSoleRealty : Bool
  allNetRemitted : Bool
  dismissAndExit : Bool
  lifetimeWholeSub : Bool
  correctiveRelief : Bool
  incidental : Nat
  gross : Nat
  personalRent : Nat
  totalRent : Nat
  deriving Repr, ToJson, FromJson

structure CoalProvision where
  domesticWritten : Bool
  prescribedExclusiveActivities : Bool
  restrictedAssets : Bool
  fairValuePreceding : Nat
  presentLiability : Nat
  retiredHealthPaid : Nat
  deriving Repr, ToJson, FromJson

inductive SpecializedBody where
  | instrument (before1984 titleRevenue or501l : Bool)
  | mutualForm (q : MemberUtility)
  | savings (creditWithoutStock bankReserveAndInsurance reserveOnly nonprofitMutual : Bool)
    (formationStamp reserveIncome gross : Nat)
  | insurer (nonlife mutualForm staffOverlap : Bool) (groupGross groupPremiums : Nat)
  | agriculturalCredit (jointOperation approvedOwnership : Bool) (fixedBP legalBP : Nat)
  | coalLiability (p : CoalProvision)
  | withdrawalTrust (eligibleERISA exclusivePurpose qualifiedInvestment dissolution : Bool)
  | legacyVeterans (before1880 insuranceForVeterans : Bool) (members veterans : Nat)
  | pension4049 | railroadTrust
  | stateHighRisk (soleStatePurpose designatedResidentRiskPool noInurement : Bool)
  | industrialAccident (stateReimbursement allPrescribedInsurers returnAndLowerRates : Bool) (established : Nat)
    (publicInsurer allEligibleEmployers stateCommitmentReversion stateBoard : Bool)
  | healthIssuer (qualifiedCoop fundedCompliant notice noInurement limitedLobby noIntervention : Bool)
  | plan401 | educationPool501f (exclusivelyInvestAndReturn controlled eligibleEducationalMembers : Bool)
  deriving Repr, ToJson, FromJson

def utilityReceipt (q : MemberUtility) (t : PowerPayment) :=
  ((q.cashflows.filter (fun z => z.1 == t)).map Prod.snd).sum

def remainingLoad (x : MemberUtility) :=
  if x.recoveryYear == 0 || x.recoveryYear > 7 then 0 else
    ((x.memberMWh.take 7).map fun sold => x.baseMWh-sold).sum-x.previouslySold

def disregard501 (x : MemberUtility) : PowerPayment → Bool
  | .telephoneInterchange | .directory | .debtPrepay => x.telephone
  | .qualifiedPole | .grantEmergency | .governmentGrant => x.telephone || x.electric
  | .fercTransmission | .outsideDistribution | .connectedDistribution |
    .decommissioning | .conversion => x.electric
  | _ => false

def member85 (x : MemberUtility) :=
  let revenue := ((x.cashflows.filter (fun z => !disregard501 x z.1)).map Prod.snd).sum
  let members := utilityReceipt x .eligibleMember + if x.electric then
      utilityReceipt x .indirectMember + utilityReceipt x .election45J else 0
  let units := max 1 x.eligibleSaleMWh
  let power := if x.electric then min x.eligibleSaleMWh (remainingLoad x)*utilityReceipt x .loadSale else 0
  x.eligibleOrganization && revenue > 0 && 100*(units*members+power) ≥ 85*units*revenue

def coalBenefitCapacity (p : CoalProvision) :=
  100*p.fairValuePreceding-110*p.presentLiability

def special501 : SpecializedBody → Nat × Bool
  | .instrument a b c => (1,a || b || c)
  | .mutualForm q => (12,member85 q)
  | .savings a b c mutualForm stamp support gross =>
    (14,mutualForm && (a || (stamp < 19570901 && (b || (c && 100*support ≥ 85*gross)))))
  | .insurer nonlife mutualForm shared gross premium =>
    (15,nonlife && premium ≤ gross && ((gross ≤ 600000 && premium*2 > gross) ||
      (mutualForm && !shared && gross ≤ 150000 && 100*premium > 35*gross)))
  | .agriculturalCredit purpose owned rate state => (16,purpose && owned && rate ≤ max state 800)
  | .coalLiability p => (21,p.domesticWritten && p.prescribedExclusiveActivities && p.restrictedAssets &&
      100*p.retiredHealthPaid ≤ coalBenefitCapacity p)
  | .withdrawalTrust a b c d => (22,a && b && c && d)
  | .legacyVeterans a b n v => (23,a && b && v ≤ n && 4*v > 3*n)
  | .pension4049 => (24,true)
  | .stateHighRisk a b c => (26,a && b && c)
  | .industrialAccident a b c date e f g h =>
    (27,(a && b && c && date < 19960601) || (e && f && g && h))
  | .railroadTrust => (28,true)
  | .healthIssuer a b c d e f => (29,a && b && c && d && e && f)
  | .plan401 => (401,true)
  | .educationPool501f a b c => (3,a && b && c)

def pooledRisk (p : RiskPool) :=
  p.exclusiveAllowedRisksAndEducation && p.charityMembersIncludingRemoval && p.stateAuthority &&
    p.stateTaxExempt && p.startupFromOutside ≥ 1000000 && p.electedByMembers && p.eligibilityNoticeAndPolicyCutoff

def necessaryCHNA (h : ClinicRule) :=
  h.yearsAfterAssessment.any (· ≤ 2) && h.publicInput && h.published && h.proposedStrategyAdopted

def meetsHospital501 (h : ClinicRule) :=
  !h.licensedOrDesignated ||
   (necessaryCHNA h && h.writtenAidEligibilityBasisProcessCollectionsAndPublicity && h.writtenEmergencyAccess &&
    h.amountsGenerallyBilled && h.prohibitsGross && h.reasonableEligibilityBeforeExtraordinaryCollection)

def meetsTitleLimits (r : TitleRestriction) :=
  r.eligibleOwner && r.directSoleRealty && r.allNetRemitted && r.dismissAndExit &&
    100*r.personalRent ≤ 15*r.totalRent && (10*r.incidental ≤ r.gross || r.correctiveRelief)

structure OrganizationalFacts where
  denied503 : Bool := false
  insurance : CommercialPolicy := .none
  substantialInsurance : Bool := false
  raceOrColorRestriction : Bool := false
  religionRestriction : Bool := false
  qualifiesReligiousException : Bool := false
  clinics : List ClinicRule := []
  standard : Option TaxExempt.Entity := none
  special : Option SpecializedBody := none
  checks : Option StatusLedger := none
  central : Option EntityIncomeLaw.CentralServices := none
  provider : Option EntityIncomeLaw.Provider := none
  care : Option EntityIncomeLaw.Nursery := none
  elect : Option EntityIncomeLaw.ElectoralPeriod := none
  years : Option TaxExempt.Years := none
  designation : Option EntityIncomeLaw.Designations := none
  counseling : Option EntityIncomeLaw.ConsumerAdvice := none
  title : Option TitleRestriction := none
  pool : Option RiskPool := none
  deriving Repr, FromJson, ToJson

structure ClassificationReport where
  classification : Option (Nat × Bool)
  acceptedGivenFacts : Option Bool
  clubDenied : Bool
  stateClassOnly : Option EntityIncomeLaw.CategoryResult
  status : Option NonprofitStatusReport
  coopUS : Option (Bool × Bool)
  coopCA : Option (Bool × Bool)
  childcare : Option (Bool × Bool)
  hospitalSponsor : Option (Bool × Bool)
  hasElection : Option Bool
  allowances : Option TaxExempt.Limits
  sanctions : Option EntityIncomeLaw.OrderResult
  stateSanctions : Option EntityIncomeLaw.OrderResult
  counselDenied : Option Bool
  insuranceCompartment : Bool
  beneficialPool : Bool
  hospitalFailures : Nat
  chnaFailures : Nat
  deriving Repr, DecidableEq, ToJson

def classifyTaxBody (x : OrganizationalFacts) : ClassificationReport :=
  let status := x.checks.map checkNonprofitStatus
  let coop := x.central.map (EntityIncomeLaw.healthCoop false)
  let nursery := x.care.map (EntityIncomeLaw.educationalCare false)
  let covered := x.pool.any pooledRisk
  let designation := x.designation.map (EntityIncomeLaw.restrictions false)
  let limits := x.years.bind EntityIncomeLaw.electionResult
  let election := x.elect.map EntityIncomeLaw.statuteInEffect
  let counseling := x.counseling.map EntityIncomeLaw.adviceDisqualifies
  let failClinics := (x.clinics.filter fun q => !meetsHospital501 q).length
  let recognized := x.standard.bind (EntityIncomeLaw.membershipByClass 0)
  let classification := match x.standard,x.special with
    | some st,none => recognized.map fun t => (TaxExempt.code st,t.meetsCategoryOnly)
    | none,some sp => some (special501 sp)
    | none,none =>
       if covered || (coop.any Prod.fst) then some (3,true) else none
    | _,_ => none
  let key := (classification.map Prod.fst).getD 0
  let denied := status.any fun q =>
    (key == 3 && q.requirements.any (fun t => t.cannotUse501c3Under508a || t.termsPreventEntityExemption)) ||
    (key == 4 && q.welfareBar.getD false) ||
    ((key == 9 || key == 17) && q.planUS.any (fun t => t.discriminationPrecludesExemption || !t.noticeRuleSatisfied))
  let clubDenied := key == 7 && (x.raceOrColorRestriction || (x.religionRestriction && !x.qualifiesReligiousException))
  let relevant := key == 3 || key == 4
  let commercial := relevant && !covered && (x.insurance == .commercial || x.insurance == .otherAnnuity)
  let rejected := x.denied503 || denied || clubDenied || designation.any EntityIncomeLaw.OrderResult.exemptionAndApplicationSuspended ||
    (relevant && (counseling.getD false || (commercial && x.substantialInsurance))) ||
    (key == 25 && x.title.any (fun t => !meetsTitleLimits t)) ||
    (key == 3 && ((election.getD true && limits.any TaxExempt.Limits.denialTriggerUSCA) ||
      (failClinics > 0 && failClinics == (x.clinics.filter ClinicRule.licensedOrDesignated).length)))
  let exempt := if key == 3 && election.getD false && limits.isNone && !rejected then none
     else classification.map fun z => z.2 && !rejected
  { classification := classification
    acceptedGivenFacts := exempt
    clubDenied := clubDenied
    stateClassOnly := x.standard.bind fun t => EntityIncomeLaw.membershipByClass (TaxExempt.code t) t
    status := status
    coopUS := coop
    coopCA := x.central.map (EntityIncomeLaw.healthCoop true)
    childcare := nursery
    hospitalSponsor := x.provider.map (EntityIncomeLaw.protectedSponsor)
    hasElection := election
    allowances := limits
    sanctions := designation
    stateSanctions := x.designation.map (EntityIncomeLaw.restrictions true)
    counselDenied := counseling
    insuranceCompartment := commercial && exempt.getD false
    beneficialPool := covered
    hospitalFailures := failClinics
    chnaFailures := (x.clinics.filter fun t => t.licensedOrDesignated && !necessaryCHNA t).length }

def applyClassifyTaxBody (x : OrganizationalFacts) := some (classifyTaxBody x)
def insurerBody (prem : Nat) : OrganizationalFacts :=
  { special := some (.insurer true true false 150000 prem) }

theorem mutual_premium_strict :
    (classifyTaxBody (insurerBody 52500)).acceptedGivenFacts = some false ∧
    (classifyTaxBody (insurerBody 52501)).acceptedGivenFacts = some true := by decide +kernel

def exemptionAnalysisRows (x : OrganizationalFacts) : TradeRows :=
  let v := classifyTaxBody x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let selected (n : Nat) := v.classification.any (fun z => z.1 == n)
  let body (n : Nat) := traceIf (selected n) (if v.classification.any Prod.snd then "Category met" else "Category failed")
  let utility := x.special.bind fun t => match t with | .mutualForm a => some a | _ => none
  let coal := x.special.bind fun t => match t with | .coalLiability a => some a | _ => none
  let prem := x.special.bind fun t => match t with | .insurer _ a b c d => some (a,b,c,d) | _ => none
  let designation := x.designation.filter (·.within501p2)
  let amountDueToError := (designation.map (·.incomeTaxOverpaymentDueToError)).getD 0
  let authority := (v.sanctions.map (·.creditOrRefund)).getD .none
  let qual (f : Bool × Bool × Nat × Nat → Bool) := ok (prem.any f)
  let flow (t : PowerPayment) := cashProjection utility (fun q => utilityReceipt q t)
  let branch (k : EntityIncomeLaw.PublicClass) := ok (x.elect.any (fun t => t.organizationClass == k))
  let policy (k : CommercialPolicy) := ok (x.insurance == k)
  let advise (f : EntityIncomeLaw.CreditPractice → Bool) := ok (x.counseling.any fun q => f q.practice)
  let hospital (p : ClinicRule → Bool) := countIf (!x.clinics.isEmpty) ((x.clinics.filter fun q => q.licensedOrDesignated && p q).length)

  List.flatten
    [[[ok (v.acceptedGivenFacts.any (fun z => z))],
      [traceIf (v.acceptedGivenFacts.getD false) "Apply parts II, III, VI of this subchapter separately"],
      [num (v.classification.map (fun z => z.1))]],
     List.replicate 5 [body 1],
     [[body 2],
      [body 3],
      [body 4],
      [body 4],
      [body 5],
      [body 6],
      [body 7]],
     List.replicate 3 [body 8],
     [[body 9]],
     List.replicate 3 [body 10],
     List.replicate 3 [body 11],
     [[body 12, flow .eligibleMember],
      [ok (utility.any MemberUtility.telephone)],
      [flow .telephoneInterchange],
      [flow .qualifiedPole],
      [flow .directory],
      [flow .debtPrepay],
      [ok (utility.any MemberUtility.electric)],
      [flow .qualifiedPole],
      [flow .fercTransmission],
      [flow .outsideDistribution, flow .connectedDistribution],
      [flow .outsideDistribution],
      [flow .connectedDistribution],
      [flow .decommissioning],
      [flow .conversion]],
     List.replicate 4 [flow .qualifiedPole],
     List.replicate 3 [flow .fercTransmission],
     List.replicate 4 [flow .decommissioning],
     List.replicate 3 [flow .conversion],
     [[flow .loadSale]],
     List.replicate 3 [num (utility.map remainingLoad)],
     [[num (utility.map (fun z => z.memberMWh.sum))]],
     List.replicate 4 [num (utility.map MemberUtility.baseMWh)],
     [[num (utility.map MemberUtility.recoveryYear)],
      [num (utility.map MemberUtility.recoveryYear)],
      [ok (utility.any MemberUtility.electric)],
      [flow .indirectMember],
      [flow .election45J],
      [flow .grantEmergency, flow .governmentGrant],
      [flow .grantEmergency],
      [flow .governmentGrant],
      [body 13]],
     List.replicate 7 [body 14],
     [[body 15],
      [qual (fun q => q.2.2.1 ≤ 600000)],
      [qual (fun q => 2*q.2.2.2 > q.2.2.1)],
      [qual Prod.fst],
      [qual (fun q => q.2.2.1 ≤ 150000)],
      [qual (fun q => 100*q.2.2.2 > 35*q.2.2.1)],
      [qual (fun q => q.2.1)],
      [checkIf (selected 15) "Use aggregate modified control group receipts and premiums"],
      [checkIf (selected 15) "Use aggregate modified control group receipts and premiums"],
      [body 16]],
     List.replicate 4 [body 17],
     List.replicate 4 [checkIf (selected 17) "Test benefits and employee classification with prescribed exceptions"],
     [[body 17]],
     List.replicate 3 [checkIf (selected 17) "Test benefits and employee classification with prescribed exceptions"],
     [[body 9]],
     List.replicate 6 [body 18],
     List.replicate 4 [checkIf (selected 18) "Apply actual deferral percentage, correction and 4979 to excess"],
     List.replicate 4 [body 19],
     [[traceIf false "Repealed"],
      [body 21]],
     List.replicate 5 [ok (coal.any CoalProvision.prescribedExclusiveActivities)],
     List.replicate 4 [ok (coal.any CoalProvision.restrictedAssets)],
     [[cashProjection coal (fun z => z.retiredHealthPaid)],
      [centProjection coal coalBenefitCapacity],
      [cashProjection coal (fun z => z.fairValuePreceding)],
      [centProjection coal (fun z => 110*z.presentLiability)]],
     List.replicate 3 [checkIf coal.isSome "Verify actuarial black lung liability, eligible miner and incidental expenses"],
     List.replicate 4 [ok (coal.any CoalProvision.restrictedAssets)],
     [[checkIf coal.isSome "Verify actuarial black lung liability, eligible miner and incidental expenses"],
      [checkIf coal.isSome "Verify actuarial black lung liability, eligible miner and incidental expenses"]],
     List.replicate 9 [body 22],
     [[body 23],
      [body 24]],
     List.replicate 4 [body 25],
     [[ok (x.title.any (fun z => z.directSoleRealty))],
      [ok (x.title.any (fun z => z.allNetRemitted))],
      [ok (x.title.any (fun z => z.directSoleRealty))]],
     List.replicate 6 [ok (x.title.any (fun z => z.eligibleOwner))],
     List.replicate 5 [ok (x.title.any (fun z => z.dismissAndExit))],
     List.replicate 4 [ok (x.title.any (fun z => z.lifetimeWholeSub))],
     [[traceIf (x.title.any fun q => !q.lifetimeWholeSub) "If status ceased, test new corporation asset assumption"],
      [ok (x.title.any (fun z => 100*z.personalRent ≤ 15*z.totalRent))],
      [cashProjection x.title (fun z => z.incidental)],
      [ok (x.title.any (fun z => 10*z.incidental ≤ z.gross || z.correctiveRelief))]],
     List.replicate 12 [body 26],
     List.replicate 15 [body 27],
     [[body 28]],
     List.replicate 6 [body 29],
     [[body 101],
      [ok (v.coopUS.any (fun z => z.1))],
      [ok (x.central.any (fun z => z.solePurposesAndCentralServicesExerciseExemptFunctions))],
      [ok (x.central.any (fun z => EntityIncomeLaw.namedServices false z))]],
     List.replicate 4 [ok (x.central.any (fun z => EntityIncomeLaw.eligibleHospitals false z))],
     [[ok (x.central.any (fun z => z.cooperative && z.allocatesOrPaysAllNetByServices && z.withinEightAndHalfMonths))],
      [ok (x.central.any (fun z => !z.issuedStock || z.allOutstandingStockHeldByPatrons))],
      [ok (v.coopUS.any (fun z => z.2))]],
     List.replicate 7 [ok (x.special.any (fun z => (special501 z).1 == 3 && (special501 z).2))],
     [[body 5],
      [ok (v.allowances.any (fun z => z.denialTriggerUSCA))],
      [ok (v.allowances.any (fun z => z.fourYearExceedsTotal))],
      [ok (v.allowances.any (fun z => z.fourYearExceedsGrassroots))],
      [centProjection v.allowances (fun z => z.currentNontaxableCents)],
      [cashProjection x.years (fun z => z.current.advocacy)],
      [centProjection v.allowances (fun z => z.currentNontaxableCents)],
      [cashProjection x.years (fun z => z.current.grassroots)],
      [ratioIf v.allowances.isSome ((v.allowances.map TaxExempt.Limits.currentNontaxableCents).getD 0) 400]],
     List.replicate 3 [ok (v.hasElection.any (fun z => z))],
     [[ok (x.elect.any (fun z => EntityIncomeLaw.electionClass z.organizationClass))],
      [branch (.item170b1A 2)],
      [branch (.item170b1A 3)],
      [branch (.item170b1A 4)],
      [branch (.item170b1A 6)],
      [branch (.item170b1A 9)],
      [branch .support509a2],
      [branch .support509a3WithoutLastSentence]],
     List.replicate 4 [ok (x.elect.any (fun z => z.churchOrIntegratedAuxiliarySelfOrAffiliate))],
     [[ok (v.hasElection.any (fun z => z))],
      [num (x.elect.bind EntityIncomeLaw.ElectoralPeriod.madeAsPrescribed)],
      [num (x.elect.bind EntityIncomeLaw.ElectoralPeriod.revokedAsPrescribed)]],
     List.replicate 4 [ok (v.hasElection.any (fun z => !z))],
     [[ok (x.years.any (fun z => z.expensesAndAbsenceOfAffiliatesReviewed))],
      [ok v.clubDenied]],
     List.replicate 4 [ok (selected 7 && x.qualifiesReligiousException)],
     List.replicate 4 [body 3],
     [[ok (v.childcare.any (fun z => z.1))],
      [ok (x.care.any (fun z => z.substantiallyAllEnablesGainfulEmployment))],
      [ok (x.care.any (fun z => z.availableToPublic))]],
     List.replicate 5 [body 1],
     [[ok (x.substantialInsurance && !v.beneficialPool)]],
     List.replicate 4 [ok v.insuranceCompartment],
     [[policy .belowCost],
      [policy .incidentalHMO],
      [policy .churchProperty],
      [policy .churchEmployee],
      [policy .qualifyingGiftAnnuity],
      [policy .otherAnnuity]],
     List.replicate 3 [policy .qualifyingGiftAnnuity],
     List.replicate 4 [ok v.beneficialPool],
     [[ok (x.pool.any (fun z => z.exclusiveAllowedRisksAndEducation))],
      [ok (x.pool.any (fun z => z.charityMembersIncludingRemoval))],
      [ok v.beneficialPool],
      [ok v.beneficialPool],
      [ok (x.pool.any (fun z => z.stateAuthority))],
      [ok (x.pool.any (fun z => z.stateTaxExempt))],
      [cashProjection x.pool (fun z => z.startupFromOutside)],
      [ok (x.pool.any (fun z => z.electedByMembers))]],
     List.replicate 4 [ok (x.pool.any (fun z => z.eligibilityNoticeAndPolicyCutoff))],
     [[ok (x.pool.any (fun z => z.charityMembersIncludingRemoval))],
      [ok v.beneficialPool],
      [cashProjection x.pool (fun z => z.startupFromOutside)],
      [cashProjection x.pool (fun z => z.startupFromOutside)],
      [ok (v.hospitalSponsor.any (fun z => z.1))],
      [ok (v.sanctions.any (fun z => z.exemptionAndApplicationSuspended))]],
     List.replicate 6 [ok (x.designation.any (fun z => z.within501p2))],
     [[ok (v.sanctions.any (fun z => z.exemptionAndApplicationSuspended))]],
     [[num (designation.map (fun z => max 20031111 z.firstPublicationStamp))],
      [num (designation.map (·.firstPublicationStamp))],
      [countIf designation.isSome 20031111],
      [num (designation.bind EntityIncomeLaw.Designations.allRescindedStamp)],
      [ok (v.sanctions.any (fun z => z.cannotDeductContributionsUnderFederalTitle))],
      [ok (v.sanctions.any (fun z => z.challengeOfDesignationPeriodDenialOrSuspensionBarredHere))],
      [ok (designation.any EntityIncomeLaw.overpaid)],
      [ok (designation.any (·.exemptionSuspendedForOneOrMorePeriods))],
      [ok (designation.any (·.everyDesignationFoundErroneousByAuthority))],
      [val (amountDueToError > 0) amountDueToError],
      [val (authority == .mandatoryWithInterest amountDueToError) amountDueToError],
      [val (authority == .permittedDespiteBarWithInterest amountDueToError) amountDueToError],
      [ok (v.sanctions.any (fun z => z.irsMustUpdateListAndPublishNotice))],
      [ok (v.counselDenied.any (fun z => z))],
      [advise EntityIncomeLaw.practicesAllowed],
      [advise EntityIncomeLaw.CreditPractice.tailored],
      [advise (fun t => !t.loansWithInterestOrFees && !t.negotiatesLoans)],
      [advise (fun t => !t.creditRepairMoreThanIncidental)],
      [advise (fun t => !t.chargesSeparatelyForCreditRepair)],
      [advise (fun t => !t.refusesForInabilityToPayOrIneligibilityOrRefusalOfDebtPlan)]],
     List.replicate 3 [advise EntityIncomeLaw.CreditPractice.reasonableFeesWaivableForInability],
     [[advise (fun t => !t.chargesImpermissiblePercentageOfDebtPaymentsOrSavings)],
      [advise EntityIncomeLaw.CreditPractice.broadPublicControlThroughout],
      [advise EntityIncomeLaw.CreditPractice.broadPublicControlThroughout],
      [advise (fun t => t.maxInsiderVotesExcludingIndependentDebtBP ≤ 2000)],
      [advise (fun t => t.maxInsiderVotesIncludingIndependentDebtBP ≤ 4900)]],
     List.replicate 4 [advise (fun t => t.interests.all EntityIncomeLaw.stakePermitted)],
     [[advise (fun t => !t.receivedForPlanReferralsOrPaidForConsumerReferrals)],
      [ok (x.counseling.any (fun z => z.charity3orSocial4 == 3 && EntityIncomeLaw.categoryExtra z))],
      [ok (x.counseling.any (fun z => z.solicitsDuringInitialCounselingOrService))],
      [cashProjection x.counseling (fun z => z.creditorRevenueFromPlanServices)]],
     List.replicate 5 [num (x.counseling.map (fun z => EntityIncomeLaw.counselingRate z))],
     [[ok (x.counseling.any (fun z => z.noticeOfApplicationForCounselingRecognition))]],
     List.replicate 5 [ok (x.counseling.any (fun z => z.publicEducationOrCounselingSubstantialPurpose))],
     [[cashProjection x.counseling (fun z => z.creditorRevenueFromPlanServices)],
      [countIf (!x.clinics.isEmpty) v.hospitalFailures],
      [hospital necessaryCHNA],
      [hospital ClinicRule.writtenAidEligibilityBasisProcessCollectionsAndPublicity],
      [hospital ClinicRule.amountsGenerallyBilled],
      [hospital ClinicRule.reasonableEligibilityBeforeExtraordinaryCollection]],
     List.replicate 5 [hospital ClinicRule.licensedOrDesignated],
     [[countIf (!x.clinics.isEmpty) v.hospitalFailures],
      [hospital necessaryCHNA],
      [hospital (fun q => q.yearsAfterAssessment.any (· ≤ 2))],
      [hospital ClinicRule.proposedStrategyAdopted],
      [hospital ClinicRule.publicInput],
      [hospital ClinicRule.publicInput],
      [hospital ClinicRule.published]],
     List.replicate 7 [hospital ClinicRule.writtenAidEligibilityBasisProcessCollectionsAndPublicity],
     [[hospital ClinicRule.writtenEmergencyAccess],
      [hospital ClinicRule.amountsGenerallyBilled],
      [hospital ClinicRule.amountsGenerallyBilled],
      [hospital ClinicRule.prohibitsGross],
      [hospital ClinicRule.reasonableEligibilityBeforeExtraordinaryCollection],
      [checkIf (!x.clinics.isEmpty) "Apply regulatory relief, facility-specific failure treatment and 4959"]]]

def body501CalcRule (k : String) (x : OrganizationalFacts) : Option (Resolution ClassificationReport) := do
  guard (["US:501"].contains k)
  let r ← applyClassifyTaxBody x
  return .onlyWhen true r r

theorem body501Calc_exact (k : String) (x : OrganizationalFacts) (r : ClassificationReport) :
    resolve (body501CalcRule k) x = some r ↔ permits (body501CalcRule k) x r :=
  prescribed_effect _ _ _

inductive Body501Question where
  | exemptionAnalysis (facts : OrganizationalFacts)
  deriving Repr, ToJson, FromJson

def body501Plan : Body501Question → Plan TradeEffect
  | .exemptionAnalysis x => ⟨"US:501",exemptionAnalysisRows x⟩

abbrev body501Rule := readPlan body501Plan
theorem body501_cases (k : String) (x : Body501Question) (v : Judgments TradeEffect) :
    resolve (body501Rule k) x = some v ↔ permits (body501Rule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
