import TaxLaw.DisasterRules
import TaxLaw.Households

namespace TaxLaw.Disaster
open SourceReading Lean California

inductive Payment where
  | personalFamilyLivingFuneral | residenceOrContents | carrierDeathOrPersonalPhysicalInjury
  | governmentalGeneralWelfare | air406 | mitigationStaffordOrNationalFloodAtEnactment
  | other
  deriving DecidableEq

structure Assistance where
  category : Payment
  paidToOrForIndividual : Bool
  amount : Nat
  expenseAlreadyCovered : Nat
  terrorMilitary692orFederal165 : Bool
  catastrophicCarrierOrOtherPerSecretary : Bool
  applicableAuthorityWarrantsAssistance : Bool
  reasonableNecessaryAndAttributed : Bool
  propertyOwnerHazardMitigationNotDisposition : Bool
  identifiedUnder139e : Bool

def isDisaster (x : Assistance) :=
  x.terrorMilitary692orFederal165 || x.catastrophicCarrierOrOtherPerSecretary ||
    (x.category == .governmentalGeneralWelfare && x.applicableAuthorityWarrantsAssistance)

def generalPayment (x : Assistance) :=
  if x.paidToOrForIndividual && isDisaster x &&
    ((x.category == .personalFamilyLivingFuneral || x.category == .residenceOrContents) &&
     x.reasonableNecessaryAndAttributed || x.category == .carrierDeathOrPersonalPhysicalInjury ||
     x.category == .governmentalGeneralWelfare)
  then x.amount-x.expenseAlreadyCovered else 0

structure FederalRelief where
  excluded : Nat
  barredWageCompensationSelfEmploymentBase : Nat
  prohibitedExpenditureDeductionOrCredit : Nat
  prohibitedBasisIncrease : Nat

def relief (x : Assistance) : FederalRelief :=
  let mitigate := if x.category == .mitigationStaffordOrNationalFloodAtEnactment &&
    x.propertyOwnerHazardMitigationNotDisposition then x.amount else 0
  let exempt := generalPayment x + mitigate
  if x.identifiedUnder139e then ⟨0,exempt,0,0⟩
  else if x.category == .air406 then ⟨x.amount,0,0,0⟩
  else ⟨exempt,exempt,exempt,mitigate⟩

def assistance : Article "US:139" := ⟨direct (fun _ => true) relief⟩

-- The date tested here is the date of the DECLARATION.
-- §165(h)(6) instead tests the incident period.
structure FirePayment where
  taxYear : Nat
  paidToOrForIndividual : Bool
  declaration165iForestOrRangeFire : Option Date
  compensatesResultingHarm : Bool
  gross : Nat
  otherwiseCompensatedPortion : Nat
  lostWagesPaidByEmployerPortion : Nat
  deriving Repr, FromJson, ToJson

inductive Authority where
  | noRule | publicLaw118_148 | code139M
  deriving Repr, ToJson, DecidableEq

def instrument (p : FirePayment) : Authority :=
  if p.taxYear < 2020 then .noRule else if p.taxYear < 2026 then .publicLaw118_148 else .code139M

def federalFire (p : FirePayment) :=
  if p.paidToOrForIndividual && p.compensatesResultingHarm && instrument p != .noRule &&
     p.declaration165iForestOrRangeFire.any (fun d =>
       d.stamp > 20141231 && (instrument p == .publicLaw118_148 || d.stamp < 20270101)) then
    p.gross-p.lostWagesPaidByEmployerPortion-p.otherwiseCompensatedPortion else 0

def wildfireCode : Article "US:139M" :=
  ⟨direct (fun p => instrument p == .code139M)
    (fun p => (federalFire p,"No deduction/credit on covered expenditure or property basis increase to this extent"))⟩

theorem correct_vintage (p : FirePayment) (h : p.taxYear = 2025) :
    instrument p = .publicLaw118_148 ∧
    wildfireCode.rule.run (Subject.mk (some true) p) = Decision.outside := by
  have k : instrument p = .publicLaw118_148 := by simp [instrument,h]
  refine ⟨k,?_⟩
  change applyWhen _ (instrument p == .code139M) _ = _
  simp [applyWhen,k,unavailable]

def stateDeclinesFireAct : Article "CA:17158.5" :=
  ⟨direct (fun a : Authority => a == .publicLaw118_148) (fun _ => false)⟩

inductive Incident where
  | butte2015 | northBay2017 | camp2018 | thomas2017 | woolsey2018 | kincade2019 | zogg2020 | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Origin where
  | fireVictimsTrust8053 | southernCaliforniaEdison | pgeOrSubsidiary | otherSettlement | notEntitySettlement
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Route where | trust | edison | kincade | zogg | general
  deriving Repr, ToJson, DecidableEq

structure Claim where
  taxYear : Nat
  incident : Incident
  applicableCounty : String
  relatesToCAFire : Bool
  governorEmergencyOrStaffordEmergencyOrMajor : Bool
  inDamagedArea : Bool
  ownershipOfRealProperty : Bool
  residence : Bool
  placeOfBusiness : Bool
  expensesIncurred : Bool
  expensesPaid : Bool
  source : Origin
  amount : Nat
  deriving Repr, ToJson, FromJson

def counties : Incident → List String
  | .butte2015 => ["Amador","Calaveras"]
  | .northBay2017 => ["Napa","Sonoma","Lake","Butte","Mendocino","Solano"]
  | .camp2018 => ["Butte"]
  | .thomas2017 => ["Ventura","Santa Barbara"]
  | .woolsey2018 => ["Ventura","Los Angeles"]
  | .kincade2019 => ["Sonoma"]
  | .zogg2020 => ["Shasta","Tehama"]
  | .other => []

def personOrOwner (corp : Bool) (x : Claim) := x.ownershipOfRealProperty || (!corp && x.residence)

def oldClaim (corp : Bool) (x : Claim) (edison : Bool) :=
  let kind := if edison then x.taxYear < 2027 && x.source == .southernCaliforniaEdison &&
      (x.incident == .thomas2017 || x.incident == .woolsey2018)
    else x.taxYear < 2028 && x.source == .fireVictimsTrust8053 &&
      (x.incident == .butte2015 || x.incident == .northBay2017 || x.incident == .camp2018)
  x.relatesToCAFire && kind && (counties x.incident).contains x.applicableCounty &&
    x.expensesPaid && x.expensesIncurred && (personOrOwner corp x || edison && x.placeOfBusiness)

def settled (corp : Bool) (x : Claim) :=
  x.relatesToCAFire && 2021 ≤ x.taxYear && x.taxYear < 2030 &&
    x.governorEmergencyOrStaffordEmergencyOrMajor && x.inDamagedArea &&
    (x.expensesPaid || x.expensesIncurred) && (personOrOwner corp x || x.placeOfBusiness) &&
    x.source != .notEntitySettlement

def pgeClaim (corp : Bool) (i : Incident) (x : Claim) :=
  2020 ≤ x.taxYear && x.taxYear < 2028 && x.relatesToCAFire && x.incident == i &&
    (counties i).contains x.applicableCounty && x.source == .pgeOrSubsidiary &&
    (x.expensesPaid || x.expensesIncurred) && (personOrOwner corp x || x.placeOfBusiness)

def qualifies (corp : Bool) : Route → Claim → Bool
  | .trust, x => oldClaim corp x false
  | .edison, x => oldClaim corp x true
  | .kincade, x => pgeClaim corp .kincade2019 x
  | .zogg, x => pgeClaim corp .zogg2020 x
  | .general, x => settled corp x

def routes (corp : Bool) (x : Claim) := [Route.trust,.edison,.kincade,.zogg,.general].filter fun r => qualifies corp r x

def excludedCA (corp : Bool) (x : Claim) := if (routes corp x).isEmpty then 0 else x.amount

theorem only_once (corp : Bool) (x : Claim) (r : Route) (accepted : r ∈ routes corp x) :
    excludedCA corp x = x.amount := by
  have pos : routes corp x ≠ [] := by grind
  simp [excludedCA,pos]

theorem individual_only (x : Claim) (owner : x.ownershipOfRealProperty = false)
    (noBusiness : x.placeOfBusiness = false) : excludedCA true x = 0 := by
  simp [excludedCA,routes,qualifies,oldClaim,settled,pgeClaim,personOrOwner,owner,noBusiness]

inductive Documentation where
  | annualListToFTBOnRequest -- names, addresses, payment dates and amounts
  | prescribedSettlementProofToFTBOnRequest
  | prescribedSettlementProofToFTBOrClaimantAndTaxpayerMustProvideInformationOnRequest
  | woolseyCorporateDocumentationTextNeedsReview

structure Eligibility where
  excluded : Nat
  requiredInformation : Documentation
  specialOneYearWindowForPreenactmentBarredRefunds : Bool
  repealStamp : Nat

def determine (company : Bool) (r : Route) (x : Claim) : Eligibility :=
  match r with
  | .trust => ⟨x.amount,.annualListToFTBOnRequest,true,20280101⟩
  | .edison =>
    let proof := if company && x.incident == .woolsey2018 then
      Documentation.woolseyCorporateDocumentationTextNeedsReview else .prescribedSettlementProofToFTBOnRequest
    ⟨x.amount,proof,true,20271201⟩
  | .kincade | .zogg => ⟨x.amount,.prescribedSettlementProofToFTBOnRequest,false,20281201⟩
  | .general => ⟨x.amount,.prescribedSettlementProofToFTBOrClaimantAndTaxpayerMustProvideInformationOnRequest,false,20301201⟩

def coverage (co : Bool) (r : Route) := direct (qualifies co r) (determine co r)
def trustIndividual : Article "CA:17138.5" := ⟨coverage false .trust⟩
def edisonIndividual : Article "CA:17138.6" := ⟨coverage false .edison⟩
def wildfireIndividual : Article "CA:17138.7" := ⟨coverage false .general⟩
def trustCompany : Article "CA:24309.3" := ⟨coverage true .trust⟩
def edisonCompany : Article "CA:24309.1" := ⟨coverage true .edison⟩
def wildfireCompany : Article "CA:24309.2" := ⟨coverage true .general⟩

structure Mitigation where
  year : Nat
  qualifiedActivityAndOwnerOfTargetStructure : Bool
  governmentCode8654orPublicResources91510 : Bool
  financialAssistance : Nat

def supported (x : Mitigation) :=
  2024 ≤ x.year && x.year < 2031 && x.qualifiedActivityAndOwnerOfTargetStructure &&
    x.governmentCode8654orPublicResources91510

def reports : List String :=
  ["Measure potential beneficiaries and total funds for relief to qualifying high-fire-area owners",
   "Gov. §8654.4 joint authority must report available funds and individuals under Gov. §9795 by 2029-12-01",
   "FTB may supply requested available excluded-amount data despite §19542, which binds the recipient",
   "OES must report available grant funds and individuals/entities under Gov. §9795 by 2031-12-01"]

def harden (co : Bool) := direct (fun _ => true) (fun x : Mitigation =>
  (if supported x then x.financialAssistance else 0,20311201,if co then [] else reports))
def protection : Article "CA:17138.8" := ⟨harden false⟩
def corporateProtection : Article "CA:24308.10" := ⟨harden true⟩

-- One nonwage amount otherwise includible on Schedule 1. No
-- medical, injury, mitigation, employment or investment treatment.
structure Settlement where
  taxpayer : Personal.Input
  wildfirePayment : FirePayment
  statePayment : Claim
  otherwiseOrdinaryTaxableNoninvestmentNonwage : Bool
  deriving Repr, ToJson, FromJson

structure ReturnResult where
  periodAuthority : Authority
  noDoubleBenefitUpTo : Nat
  excludedFederal : Nat
  possibleStateSections : List Route
  excludedState : Nat
  stateAdjustment : Int
  owner : Personal.Output
  deriving Repr, ToJson

def includePayment (s : Settlement) : Except String ReturnResult := do
  let x := s.taxpayer
  let h := x.base.household
  let a := x.base.california.adjustments
  let u := s.wildfirePayment
  let c := s.statePayment
  if !s.otherwiseOrdinaryTaxableNoninvestmentNonwage || !u.paidToOrForIndividual ||
    u.lostWagesPaidByEmployerPortion != 0 || !u.compensatesResultingHarm || c.taxYear != 2025 ||
    u.taxYear != 2025 || c.amount != u.gross || u.otherwiseCompensatedPortion > u.gross ||
    u.declaration165iForestOrRangeFire.any (fun d => !d.valid || d.year > 2025) then
    throw "Check wildfire declaration, the same payment and otherwise ordinary nonwage taxability"
  if h.otherIncome != 0 || h.iraContributions != 0 || h.studentLoanInterest != 0 ||
    h.socialSecurity != 0 || x.child.isSome || x.casualties?.isSome || Personal.has2555 x ||
    x.base.california.residence.source?.isSome || a.otherAdditions != 0 || a.otherSubtractions != 0 then
    throw "Review competing loss, MAGI, sourcing, reimbursement or previously included payments"
  let us := federalFire u
  let ca := excludedCA false c
  let diff := (us:Int)-ca
  let state := {x.base.california with adjustments := Personal.supportAdjustment a diff}
  let input := {x.base with household := {h with otherIncome := (u.gross:Int)-us},california := state}
  let tax ← Personal.calculate {x with base := input}
  return ⟨instrument u,us,us,routes false c,ca,diff,tax⟩

def wildfire (federal : Bool) : Settlement :=
  let f : Option Date := if federal then some ⟨2025,1,8⟩ else none
  ⟨Cases.baseline,⟨2025,true,f,true,30000,0,0⟩,
    ⟨2025,.other,"Los Angeles",true,true,true,false,true,false,true,false,.otherSettlement,30000⟩,true⟩

theorem dual_exclusions (s : FirePayment) (x : Claim) (same : s.gross = x.amount) :
    let us := federalFire s
    let ca := excludedCA false x
    (s.gross-us : Nat) + ((us:Int)-ca) = (x.amount-ca : Nat) := by
  have f : federalFire s ≤ s.gross := by unfold federalFire; split <;> omega
  have c : excludedCA false x ≤ x.amount := by unfold excludedCA; split <;> omega
  simp only; omega

end TaxLaw.Disaster
