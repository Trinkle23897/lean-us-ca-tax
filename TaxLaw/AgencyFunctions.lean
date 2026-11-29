import TaxLaw.ThirdPartySummons
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
structure Information where
  providedByIndividualUnderPerjury : Bool
  qualifyingActionBasedOnInformation : Bool
  proceedsInDispute : Nat
  individualMaxGrossIfTargetIndividual : Option Nat
  principallyEnumeratedPublicDisclosures : Bool
  originallyFromClaimant : Bool
  officeFindsPlannedAndInitiated : Bool
  convictionForRole : Bool
def percentRange (x : Information) : Option (Nat × Nat) :=
  if !x.providedByIndividualUnderPerjury || !x.qualifyingActionBasedOnInformation ||
     x.proceedsInDispute ≤ 2000000 ||
     x.individualMaxGrossIfTargetIndividual.any (fun n => n≤200000) then none
  else if x.officeFindsPlannedAndInitiated && x.convictionForRole then some (0,0)
  else if x.principallyEnumeratedPublicDisclosures && !x.originallyFromClaimant then some (0,10)
  else some (if x.officeFindsPlannedAndInitiated then 0 else 15,30)
theorem strict_dispute (x : Information) (h : x.proceedsInDispute=2000000) :
  percentRange x = none := by simp [percentRange,h]
structure Church where
  officialRecordedBelief : Bool
  validInquiryNotice : Date
  examinationNoticeBothRecipients : Option Date
  conferenceRequestedBeforeExam : Bool
  reasonableOpportunity : Bool
def windows (x : Church) : Option Date × Date :=
  match x.examinationNoticeBothRecipients with
  | none => (none,add 90 x.validInquiryNotice)
  | some n =>
     (if x.conferenceRequestedBeforeExam && !x.reasonableOpportunity then none else some (add 15 n),months n 24)
def districtInquiry : Article "US:7601" :=
  ⟨direct (fun secretaryFindsPracticable : Bool => secretaryFindsPracticable)
    (fun _ => "Treasury inquiry from time to time concerning potential taxpayers and taxable objects.")⟩
def enforcementDistrict : Article "US:7604" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (summonedPartyResidesInDistrict,foundInDistrict) := q
    summonedPartyResidesInDistrict || foundInDistrict)⟩
def officialEntrance : Article "US:7606" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (coveredPlace,neededDaytimeExamination,openAtNight,officialDuty) := q
    coveredPlace && (neededDaytimeExamination || (openAtNight && officialDuty)))⟩
def authorizedService : Article "US:7608" :=
  ⟨direct (fun chargedCriminalInvestigatorSubB : Bool => chargedCriminalInvestigatorSubB)
    (fun _ => "Service of US summonses and subpoenas authorized.")⟩
def expenses : Article "US:7610" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxpayerOwnsRecords,taxpayerOrListedRoleActingAtService) := q
    if taxpayerOwnsRecords || taxpayerOrListedRoleActingAtService then "No (a)(2) payment" else "Use regulated rates and conditions")⟩
def churchExamination : Article "US:7611" :=
  ⟨direct (fun x : Church => x.officialRecordedBelief && x.validInquiryNotice.valid) windows⟩
def examinationLinks : Article "US:7613" :=
  ⟨Remedy.references ["4423","Subtitle E","Criminal Rule 41","5557","7302"]⟩
def districts : Article "US:7621" :=
  ⟨onFacts (fun _ : Unit => "President shall establish convenient internal revenue districts and may alter them.")⟩
def oaths : Article "US:7622" :=
  ⟨direct (fun designatedTreasuryOfficerOrEmployee : Bool => designatedTreasuryOfficerOrEmployee)
     (fun _ => "May administer oaths or affirmations and certify necessary papers.")⟩
def awardLimits : Article "US:7623" :=
  ⟨onFacts percentRange⟩
def agencyLimitTenths : Article "US:7624" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat => q.1 && !q.2.1)
    (fun (_agencySubstantialCoveredContribution,_otherListedReimbursement,eligibleCosts,recovery) =>
       min recovery (10*eligibleCosts))⟩
def extendCollection : Article "US:7651" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
   (fun (_possession,_organicActOrSubchapterException) => "Extend US assessment and collection provisions.")⟩
def incoming : Article "US:7652" :=
  ⟨direct (fun q : Bool × Bool × Bool × Nat => (q.1 || q.2.1) && !q.2.2.1)
     (fun (_prManufacturedWithdrawnInUS,_fromUSVItoUS,_exception5314,likeDomesticTax) => likeDomesticTax)⟩
def outgoing : Article "US:7653" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_usManufacturedIntoPR,likePRTax) => likePRTax)⟩
def territoryLinks : Article "US:7655" :=
  ⟨Remedy.references ["chapter 2","chapter 21","931","933"]⟩
end TaxLaw.Examination
