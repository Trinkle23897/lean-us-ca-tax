import TaxLaw.ExciseReimbursement

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open SharedRemedies (WorkMinutes reasonable60)

-- §21021 adopts the definition of costs under §19717. The rate at
-- issue is that statute's indexed rate for the year of service.
structure CounselPeriod where
  year : Nat
  indexedHourlyCapCents : Option Nat
  courtSpecialHourlyCapCents : Option Nat
  courtGrantsExceptionForNominalRepresentation : Bool
  paidToAttorneyOrEmployer : Bool
  time : WorkMinutes
  deriving Repr, ToJson, FromJson
def legalCost60 (p : CounselPeriod) : Option Nat := do
  let regular ← if p.year < 2001 then some 12500 else p.indexedHourlyCapCents
  guard (p.year < 2001 || (regular > 0 && regular % 1000 == 0))
  let rate := max regular (p.courtSpecialHourlyCapCents.getD regular)
  let substitute := p.courtGrantsExceptionForNominalRepresentation && p.paidToAttorneyOrEmployer
  let work := if substitute then {p.time with billedRateCents := p.time.prevailingMarketRateCents} else p.time
  return reasonable60 rate work
structure FtbInjury where
  officerOrEmployee : Bool
  recklessDisregardOfPublishedProcedure : Bool
  aggrieved : Bool
  liabilityFound : Bool
  directLossCents : Nat
  courtReductionForNegligenceCents : Nat
  courtCostsCents : Nat
  necessaryStudyAtMarketCostCents : Nat
  expertStateMaximumHourlyCents : Nat
  experts : List WorkMinutes
  counsel : List CounselPeriod
  additionalReasonableCostsAllowedCents : Nat
  positionFoundFrivolous : Bool
  penaltyOrderedCents : Option Nat
  deriving Repr, ToJson, FromJson
def ftbInjuryStanding (f : FtbInjury) :=
  f.officerOrEmployee && f.recklessDisregardOfPublishedProcedure && f.aggrieved
def reasonableCosts60 (f : FtbInjury) : Option Nat := do
  let attorneys ← f.counsel.mapM legalCost60
  return 60*(f.courtCostsCents + f.necessaryStudyAtMarketCostCents + f.additionalReasonableCostsAllowedCents) +
    (f.experts.map (reasonable60 f.expertStateMaximumHourlyCents)).sum + attorneys.sum
def ftbAward60 (f : FtbInjury) : Option Nat := do
  guard (ftbInjuryStanding f && f.liabilityFound && f.courtReductionForNegligenceCents ≤ f.directLossCents)
  let costs ← reasonableCosts60 f
  return 60*(f.directLossCents-f.courtReductionForNegligenceCents)+costs
def ftbInjuryRows (src : String) (q : FtbInjury) : Plan Effect :=
  let standing := ftbInjuryStanding q
  let liable := q.liabilityFound && standing
  let award := ftbAward60 q
  let costs := reasonableCosts60 q
  let frivolous := standing && q.positionFoundFrivolous
  ⟨src,[
    directRow standing "Taxpayer may sue California in superior court for injury from the reckless action or omission.",
    [clause award.isSome False (fraction60 (award.getD 0)),
     clause (liable && award.isNone) False (.review "Check the annual §19717 limit and judicial reduction.")],
    [clause liable False (.cents q.directLossCents)],
    [clause (liable && costs.isSome) False (fraction60 (costs.getD 0))],
    directRow liable "Consider the plaintiff's contributing negligence and omissions when assessing damages.",
    [clause frivolous False (.instruction "Court may impose a penalty of up to $10,000."),
     clause (frivolous && q.penaltyOrderedCents.any (· ≤ 1000000)) False
       (.instruction "Pay upon board notice and demand. Collect as tax under Part 10 or 11."),
     clause (q.penaltyOrderedCents.any (· > 1000000)) False (.review "Penalty exceeds the §21021 limit.")]]⟩
def nominalCounsel : CounselPeriod := ⟨2025,some 21000,none,true,true,⟨0,19500,30⟩⟩
theorem free_counsel_payee :
    legalCost60 nominalCounsel = some (19500*30) ∧
    legalCost60 {nominalCounsel with paidToAttorneyOrEmployer := false} = some 0 ∧
    legalCost60 {nominalCounsel with indexedHourlyCapCents := none} = none := by decide +kernel

inductive Adviser where
  | attorney | cpa | preparer19169b | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ProfessionalTrade where
  adviser : Adviser
  representsTaxpayer : Bool
  ftbEmployeeOrOfficer : Bool
  intentionalSettlementOrCompromiseOfAdviserTax : Bool
  exchangeForTaxpayerInformationConveyedForLiabilityAdvice : Bool
  toPerpetrateFraudOrCrime : Bool
  discoverableWithReasonableCare : Date
  actionFiled : Date
  liabilityFound : Bool
  directEconomicLossProximatelyCausedCents : Nat
  penaltyLiabilityInLossCents : Nat
  incarcerationOrCriminalSanctionLossIncludedCents : Nat
  costsCents : Nat
  actionPending : Bool
  unresolvedCriminalChargesFiled : Bool
  certifiedByExecutiveOrDelegate : Bool
  certificationComplies19542 : Bool
  deriving Repr, ToJson, FromJson
def excludedLoss (q : ProfessionalTrade) :=
  q.penaltyLiabilityInLossCents + q.incarcerationOrCriminalSanctionLossIncludedCents
def tradeLoss (q : ProfessionalTrade) := q.directEconomicLossProximatelyCausedCents-excludedLoss q
def tradeEntitlement (q : ProfessionalTrade) :=
  let exchange : TraderRights.Exchange :=
    ⟨q.representsTaxpayer && q.ftbEmployeeOrOfficer && q.intentionalSettlementOrCompromiseOfAdviserTax &&
       q.exchangeForTaxpayerInformationConveyedForLiabilityAdvice,
     q.adviser == .attorney || q.adviser == .cpa,false,q.adviser == .preparer19169b,
     q.toPerpetrateFraudOrCrime,q.discoverableWithReasonableCare,q.actionFiled,false,
     q.unresolvedCriminalChargesFiled,q.liabilityFound,tradeLoss q,q.costsCents⟩
  q.discoverableWithReasonableCare.valid && q.actionFiled.valid &&
    q.discoverableWithReasonableCare.stamp ≤ q.actionFiled.stamp && TraderRights.enticed false exchange
def tradeStay (q : ProfessionalTrade) :=
  q.actionPending && q.unresolvedCriminalChargesFiled && q.certifiedByExecutiveOrDelegate &&
    q.certificationComplies19542 && q.actionFiled.valid && q.actionFiled.year ≥ 1998
def tradeAward (q : ProfessionalTrade) : Option Nat := do
  guard (tradeEntitlement q && q.liabilityFound && excludedLoss q ≤ q.directEconomicLossProximatelyCausedCents)
  return min 50000000 (tradeLoss q + q.costsCents)
def tradedInformationRows (src : String) (q : ProfessionalTrade) : Plan Effect :=
  let eligible := tradeEntitlement q
  let liable := eligible && q.liabilityFound
  let award := tradeAward q
  ⟨src,[
    directRow eligible "Exclusive remedy for damages is a civil action against the State of California in superior court.",
    [clause award.isSome False (.cents (award.getD 0)),
     clause (liable && award.isNone) False (.review "Verify direct losses and disjoint exclusions.")],
    [clause award.isSome False (.cents (tradeLoss q))],
    [clause liable False (.cents q.costsCents)],
    [clause liable False (.instruction "Exclude civil or criminal penalties and incarceration or other criminal-sanction losses."),
     clause liable False (.cents (excludedLoss q))],
    [clause q.discoverableWithReasonableCare.valid False (.deadline (Procedure.months q.discoverableWithReasonableCare 24)),
     clause (q.actionFiled.stamp < q.discoverableWithReasonableCare.stamp) False
       (.review "Verify discovery and commencement of the two-year filing period."),
     clause True False (.instruction "No minimum amount in controversy.")],
    directRow (tradeStay q) "Court shall stay all proceedings until resolution of the certified criminal charges.",
    directRow q.toPerpetrateFraudOrCrime "Fraud or crime purpose excludes the remedy.",
    directRow (q.actionFiled.valid && q.actionFiled.year ≥ 1998) "Action filed within the operative period."]⟩
def professionalCase : ProfessionalTrade :=
  ⟨.preparer19169b,true,true,true,true,false,⟨2023,4,1⟩,⟨2025,4,1⟩,
    true,20000000,2000000,3000000,10000,true,true,true,true⟩
theorem surrender_and_time :
    tradeAward professionalCase = some 15010000 ∧
    tradeAward {professionalCase with costsCents := 45000000} = some 50000000 ∧
    tradeAward {professionalCase with actionFiled := ⟨2025,4,2⟩} = none ∧
    tradeAward {professionalCase with actionFiled := ⟨2023,3,31⟩} = none ∧
    tradeStay {professionalCase with certificationComplies19542 := false} = false := by decide +kernel

structure PrivilegeClaim where
  day : Date
  personAuthorizedBeforeIRS : Bool
  regulatedUnder330AsOfJan2000 : Bool
  stateTaxAdvice : Bool
  federalAdviceRelatedToStateMatter : Bool
  federalAdviceWithinNoncriminalAuthority : Bool
  privilegedIfAttorney950ff : Bool
  noncriminalTaxMatter : Bool
  beforeFTB : Bool
  governmentalLicenseOrPracticeDiscipline : Bool
  written : Bool
  recipientPersonOfficerWorkerAgentRepresentativeOrInterestHolder : Bool
  promotesDirectOrIndirectParticipation : Bool
  entityOrPlan : Bool
  significantFederalIncomeOrPart10Or11AvoidanceOrEvasion : Bool
  significantIncomeOrFranchiseAvoidanceOrEvasion : Bool
  deriving Repr, ToJson, FromJson
def practitioner (q : PrivilegeClaim) := q.personAuthorizedBeforeIRS && q.regulatedUnder330AsOfJan2000
def practitionerAdvice (q : PrivilegeClaim) :=
  q.stateTaxAdvice || (q.federalAdviceRelatedToStateMatter && q.federalAdviceWithinNoncriminalAuthority)
def excludedPromotion (q : PrivilegeClaim) :=
  q.written && q.recipientPersonOfficerWorkerAgentRepresentativeOrInterestHolder &&
    q.promotesDirectOrIndirectParticipation && q.entityOrPlan && q.significantIncomeOrFranchiseAvoidanceOrEvasion
def protectedCommunication (q : PrivilegeClaim) :=
  q.day.valid && q.day.stamp ≥ 20091011 && practitioner q && practitionerAdvice q &&
    q.privilegedIfAttorney950ff && !excludedPromotion q
def assertPrivilege (q : PrivilegeClaim) :=
  protectedCommunication q && q.noncriminalTaxMatter && q.beforeFTB && !q.governmentalLicenseOrPracticeDiscipline
def privilegeRows (src : String) (q : PrivilegeClaim) : Plan Effect :=
  ⟨src,[
    directRow (protectedCommunication q) "Apply the attorney-client confidentiality standard. Practitioner owes a duty of confidentiality.",
    directRow (assertPrivilege q) "May assert privilege in this noncriminal tax matter before FTB.",
    directRow true "Apply the practitioner, advice and shelter definitions.",
    directRow (practitioner q) "IRS-authorized individual subject to regulation under 31 USC §330 as of January 1, 2000.",
    directRow (practitionerAdvice q) "State advice or related, authorized noncriminal federal tax advice.",
    directRow (q.entityOrPlan && q.significantFederalIncomeOrPart10Or11AvoidanceOrEvasion) "Shelter under (a)(3)(C).",
    directRow (excludedPromotion q || q.governmentalLicenseOrPracticeDiscipline)
       "Privilege unavailable in this disciplinary proceeding or for the designated written shelter promotion.",
    directRow (q.day.valid && q.day.stamp ≥ 20091011) "Communication within the operative period."]⟩
def privilegeExample : PrivilegeClaim :=
  ⟨⟨2025,1,1⟩,true,true,true,false,false,true,true,true,false,false,true,true,true,true,true⟩
theorem protection_and_assertion :
    protectedCommunication {privilegeExample with beforeFTB := false} ∧
    assertPrivilege {privilegeExample with beforeFTB := false} = false ∧
    assertPrivilege privilegeExample ∧
    assertPrivilege {privilegeExample with written := true} = false := by decide +kernel

end TaxLaw.StateProcedureLaw
