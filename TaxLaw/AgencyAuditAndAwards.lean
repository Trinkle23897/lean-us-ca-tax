import TaxLaw.MarketEntries
import TaxLaw.AgencyFunctions
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Examination.Information
inductive InquiryDuty where
  | none | subtitleE | specialCriminal
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DisclosureAct where
  | none | records | testimony
  deriving Repr, DecidableEq, ToJson, FromJson
structure PremisesCheck where
  coveredSite : Bool
  businessHoursNight : Bool
  daytime : Bool
  deriving Repr, ToJson, FromJson

structure ComplianceReport where
  appointedDuty : InquiryDuty
  actionIndependentlyAuthorized : Bool
  financialAuthorityCertified : Bool
  statutoryExemption : Bool
  disposed : Bool
  releasedFunds : Bool
  netEnterpriseValue : Nat
  proceeds : Nat
  obligations : Nat
  necessaryExpenses : Nat
  began : California.Date
  proceedingsDone : Option California.Date
  activitiesDone : Option California.Date
  deriving Repr, ToJson, FromJson

structure DistrictStructure where
  statesUnited : Nat
  stateOrDC : Bool
  subdivide : Bool
  deriving Repr, ToJson, FromJson

structure OfficerDelegation where
  designatedTreasury : Bool
  generalOathAuthority : Bool
  deriving Repr, ToJson, FromJson

structure PolicingClaim where
  qualifyingInformation : Bool
  alreadyReimbursed : Bool
  eligibleExpenses : Nat
  recovery : Nat
  deriving Repr, ToJson, FromJson

structure PublicAward where
  claim : Examination.Information
  revenue : Nat
  addOns : Nat
  lawEnforcementRecoveries : Nat
  reportingCases : Nat
  determined : Option California.Date := none
  supplementaryDiscretionaryEligible : Bool := false
  protectedAct : DisclosureAct := .none
  reprisalDate : Option California.Date := none
  laborComplaint : Option California.Date := none
  finalLaborDecision : Option California.Date := none
  delayBadFaith : Bool := false
  prevailed : Bool := false
  backpay : Nat := 0
  lostBenefits : Nat := 0
  interest : Nat := 0
  specialLossIncludingFees : Nat := 0
  deriving Repr, ToJson, FromJson
def collectedProceeds (x : PublicAward) :=
  x.revenue+x.addOns+x.lawEnforcementRecoveries+x.reportingCases
def laborTimely (x : PublicAward) :=
  x.protectedAct != .none && x.reprisalDate.any (fun t => x.laborComplaint.any (fun d =>
    t.stamp ≤ d.stamp && civilDay d ≤ civilDay t+180))
structure DisclosureAwards where
  discretionaryAvailable : Bool
  rangeCents : Option (Nat × Nat)
  appealBy : Option California.Date
  complaintBy : Option California.Date
  potentialDeNovoFrom : Option California.Date
  reinstate : Bool
  remedyDollars : Nat
  deriving Repr, DecidableEq, ToJson
def disclosureAwards (x : PublicAward) : DisclosureAwards :=
  let r := Examination.percentRange x.claim
  let amount := collectedProceeds x
  let court := if laborTimely x && !x.delayBadFaith then
    (x.laborComplaint.map (California.Statute.plusDays 181)).filter
       (fun d => x.finalLaborDecision.all (fun t => d.stamp ≤ t.stamp)) else none
  let winner := laborTimely x && x.prevailed
  ⟨r.isNone && x.supplementaryDiscretionaryEligible,r.map (fun (a,b) => (a*amount,b*amount)),
   x.determined.map (California.Statute.plusDays 30),x.reprisalDate.map (California.Statute.plusDays 180),
   court,winner,if winner then 2*x.backpay+x.lostBenefits+x.interest+x.specialLossIncludingFees else 0⟩
def reportedClosed (x : ComplianceReport) : Option California.Date := do
  return Remedy.laterDate (← x.proceedingsDone) (← x.activitiesDone)
def auditSubmission (x : ComplianceReport) :=
  if x.statutoryExemption then (reportedClosed x).map (California.Statute.plusDays 180) else none
def toTreasury7608 (x : ComplianceReport) :=
  if x.financialAuthorityCertified && (x.disposed || x.releasedFunds) then
    x.proceeds-x.obligations-x.necessaryExpenses else 0
def agencyClaimLimit (x : PolicingClaim) :=
  if x.qualifyingInformation && !x.alreadyReimbursed then min (x.eligibleExpenses*100) (x.recovery*10) else 0
inductive AgencyResponse where
  | ref (source : String)
  | permitted (authority : Bool)
  | certification (oath papers : Bool)
  | oversight (assignedAndLawful financial advanceReport : Bool) (treasury : Nat)
      (reportBy : Option California.Date)
  | protectedAwards (available : DisclosureAwards)
  | reimbursement (maximumCents : Nat)
  deriving Repr, DecidableEq, ToJson
def incomeDisputeAward : PublicAward :=
  {claim := ⟨true,true,2000001,some 200001,false,false,false,false⟩,revenue := 1900000,
   addOns := 50000,lawEnforcementRecoveries := 20000,reportingCases := 30000,
   protectedAct := .testimony,reprisalDate := some ⟨2025,1,1⟩,laborComplaint := some ⟨2025,6,30⟩,
   prevailed := true,backpay := 70000,lostBenefits := 8000}

def districtSurveyValue (x : Bool) : AgencyResponse :=
  .permitted x

def taxedPremisesValue (x : PremisesCheck) : AgencyResponse :=
  .permitted (x.coveredSite && (x.daytime || x.businessHoursNight))

def officialFinancialAuditValue (x : ComplianceReport) : AgencyResponse :=
  .oversight (x.appointedDuty != .none && x.actionIndependentlyAuthorized) x.financialAuthorityCertified
    (x.financialAuthorityCertified && x.disposed && x.netEnterpriseValue > 50000)
    (toTreasury7608 x) (auditSubmission x)

def examinationLinksValue (x : Fin 5) : AgencyResponse :=
  .ref (["4423","subtitle E","Fed. R. Crim. P. 41","5557","7302"][x.val]?.getD "")

def revenueDistrictValue (x : DistrictStructure) : AgencyResponse :=
  .permitted (if x.subdivide then x.stateOrDC else x.statesUnited ≥ 2)

def treasuryCertificationValue (x : OfficerDelegation) : AgencyResponse :=
  .certification (x.designatedTreasury || x.generalOathAuthority) x.designatedTreasury

def whistleblowerRemedyValue (x : PublicAward) : AgencyResponse :=
  .protectedAwards (disclosureAwards x)

def stateAgencyExpenseValue (x : PolicingClaim) : AgencyResponse :=
  .reimbursement (agencyClaimLimit x)


theorem statutory_award_boundaries :
    (disclosureAwards incomeDisputeAward).rangeCents = some (30000000,60000000) ∧
    (disclosureAwards incomeDisputeAward).remedyDollars = 148000 ∧
    (disclosureAwards {incomeDisputeAward with
      claim := {incomeDisputeAward.claim with proceedsInDispute := 2000000}}).rangeCents = none :=
  by decide +kernel

def districtSurveyRows (x : Bool) : TradeRows :=


  [[traceIf x "Survey taxpayers and property to extent practicable"],
   [checkIf x "§7212"]]

def taxedPremisesRows (x : PremisesCheck) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.coveredSite && x.daytime)],
   [ok (x.coveredSite && x.businessHoursNight)],
   [checkIf x.coveredSite "§7342"]]

def officialFinancialAuditRows (x : ComplianceReport) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.financialAuthorityCertified

  List.flatten
    [List.replicate 5 [checkIf (x.appointedDuty == .subtitleE) "Verify independent authority for each official action"],
     List.replicate 5 [checkIf (x.appointedDuty == .specialCriminal) "Verify appointment, jurisdiction and separate authority"],
     List.replicate 3 [ok a],
     List.replicate 5 [checkIf a "Limited fiscal exception, only for the certified matter"],
     [[ok a],
      [ok a],
      [val a x.necessaryExpenses],
      [ok a],
      [ok (a && x.disposed && x.netEnterpriseValue > 50000), val (a && x.disposed) (toTreasury7608 x)],
      [val (a && x.releasedFunds) (toTreasury7608 x)]],
     List.replicate 3 [day (auditSubmission x)],
     [[traceIf true "Submit annual congressional report"],
      [ok (reportedClosed x).isNone],
      [dateIf true x.began],
      [day (reportedClosed x)],
      [ok x.statutoryExemption],
      [dateIf true x.began, day (reportedClosed x)],
      [val true x.necessaryExpenses, val true x.proceeds],
      [checkIf x.statutoryExemption "Required agency report and audit findings"],
      [checkIf x.statutoryExemption "Required agency report and audit findings"],
      [day (reportedClosed x)],
      [day (reportedClosed x)],
      [day x.proceedingsDone],
      [day x.activitiesDone],
      [checkIf true "Statutory personnel definition"],
      [ok x.statutoryExemption]]]

def examinationLinksRows (x : Fin 5) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.val < 2)],
   [checkIf (x.val == 0) "§4423"],
   [checkIf (x.val == 1) "Subtitle E"],
   [ok (x.val ≥ 2)],
   [checkIf (x.val == 2) "Federal Rules of Criminal Procedure 41"],
   [checkIf (x.val == 3) "§5557"],
   [checkIf (x.val == 4) "§7302"]]

def revenueDistrictRows (x : DistrictStructure) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf true "President establishes and may alter convenient districts"],
   [ok (if x.subdivide then x.stateOrDC else x.statesUnited ≥ 2)]]

def treasuryCertificationRows (x : OfficerDelegation) : TradeRows :=


  [[traceIf x.designatedTreasury "Administer oaths and certify papers"],
   [traceIf x.generalOathAuthority "Administer authorized oath or affirmation"]]

def whistleblowerRemedyRows (x : PublicAward) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := x.claim
  let z := disclosureAwards x

  List.flatten
    [List.replicate 3 [ok z.discretionaryAvailable],
     [[val true (collectedProceeds x)],
      [pay z.rangeCents.isSome ((z.rangeCents.map Prod.fst).getD 0), pay z.rangeCents.isSome ((z.rangeCents.map Prod.snd).getD 0)],
      [ok q.principallyEnumeratedPublicDisclosures],
      [ok q.originallyFromClaimant],
      [ok q.officeFindsPlannedAndInitiated, ok q.convictionForRole],
      [day z.appealBy],
      [ok z.rangeCents.isSome],
      [ok (q.individualMaxGrossIfTargetIndividual.all (· > 200000))],
      [ok (q.proceedsInDispute > 2000000)],
      [traceIf true "No contract requirement"],
      [traceIf true "May be represented"],
      [ok q.providedByIndividualUnderPerjury],
      [val true (collectedProceeds x)],
      [val true x.addOns],
      [val true (x.lawEnforcementRecoveries+x.reportingCases)],
      [val true x.lawEnforcementRecoveries],
      [val true x.reportingCases],
      [ok (x.protectedAct != .none)],
      [ok (x.protectedAct == .records)],
      [ok (x.protectedAct == .testimony)],
      [ok (laborTimely x)],
      [ok (laborTimely x)],
      [day z.potentialDeNovoFrom]],
     List.replicate 5 [checkIf (laborTimely x) "49 USC §42121(b) procedures, notice and proof with statutory substitutions"],
     [[day z.complaintBy],
      [traceIf z.potentialDeNovoFrom.isSome "Jury trial available"],
      [val z.reinstate z.remedyDollars],
      [val z.reinstate z.remedyDollars],
      [traceIf z.reinstate "Reinstate with seniority"],
      [val z.reinstate (2*x.backpay+x.lostBenefits+x.interest)],
      [val z.reinstate x.specialLossIncludingFees]],
     List.replicate 3 [traceIf (x.protectedAct != .none) "Preserve other rights. No waiver or predispute arbitration."]]

def stateAgencyExpenseRows (x : PolicingClaim) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay x.qualifyingInformation (agencyClaimLimit x)],
   [traceIf x.qualifyingInformation "Retain recovery and agency records"],
   [ok x.alreadyReimbursed]]

inductive AgencyRemediesQuestion where
  | districtSurvey (facts : Bool)
  | taxedPremises (facts : PremisesCheck)
  | officialFinancialAudit (facts : ComplianceReport)
  | examinationLinks (facts : Fin 5)
  | revenueDistrict (facts : DistrictStructure)
  | treasuryCertification (facts : OfficerDelegation)
  | whistleblowerRemedy (facts : PublicAward)
  | stateAgencyExpense (facts : PolicingClaim)
  deriving Repr, ToJson, FromJson

def agencyRemediesPlan : AgencyRemediesQuestion → Plan TradeEffect
  | .districtSurvey x => ⟨"US:7601",districtSurveyRows x⟩
  | .taxedPremises x => ⟨"US:7606",taxedPremisesRows x⟩
  | .officialFinancialAudit x => ⟨"US:7608",officialFinancialAuditRows x⟩
  | .examinationLinks x => ⟨"US:7613",examinationLinksRows x⟩
  | .revenueDistrict x => ⟨"US:7621",revenueDistrictRows x⟩
  | .treasuryCertification x => ⟨"US:7622",treasuryCertificationRows x⟩
  | .whistleblowerRemedy x => ⟨"US:7623",whistleblowerRemedyRows x⟩
  | .stateAgencyExpense x => ⟨"US:7624",stateAgencyExpenseRows x⟩

abbrev agencyRemediesRule := readPlan agencyRemediesPlan
theorem agencyRemedies_cases (k : String) (x : AgencyRemediesQuestion) (v : Judgments TradeEffect) :
    resolve (agencyRemediesRule k) x = some v ↔ permits (agencyRemediesRule k) x v :=
  prescribed_effect _ _ _

def agencyRemediesAnswer (x : AgencyRemediesQuestion) :=
  some (match x with
    | .districtSurvey q => districtSurveyValue q
    | .taxedPremises q => taxedPremisesValue q
    | .officialFinancialAudit q => officialFinancialAuditValue q
    | .examinationLinks q => examinationLinksValue q
    | .revenueDistrict q => revenueDistrictValue q
    | .treasuryCertification q => treasuryCertificationValue q
    | .whistleblowerRemedy q => whistleblowerRemedyValue q
    | .stateAgencyExpense q => stateAgencyExpenseValue q)

def agencyRemediesCalcRule (k : String) (x : AgencyRemediesQuestion) : Option (Resolution AgencyResponse) := do
  let ok : Bool := match x with
    | .districtSurvey _ => k == "US:7601"
    | .taxedPremises _ => k == "US:7606"
    | .officialFinancialAudit _ => k == "US:7608"
    | .examinationLinks _ => k == "US:7613"
    | .revenueDistrict _ => k == "US:7621"
    | .treasuryCertification _ => k == "US:7622"
    | .whistleblowerRemedy _ => k == "US:7623"
    | .stateAgencyExpense _ => k == "US:7624"
  guard ok
  let r ← agencyRemediesAnswer x
  return .onlyWhen true r r

theorem agencyRemediesCalc_exact (k : String) (x : AgencyRemediesQuestion) (r : AgencyResponse) :
    resolve (agencyRemediesCalcRule k) x = some r ↔ permits (agencyRemediesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
