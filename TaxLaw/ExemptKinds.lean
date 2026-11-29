import TaxLaw.ProhibitedPlan

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive BusinessException where
  | none | unpaidWork | donatedMerchandise | excludedRents
  deriving DecidableEq, Repr, FromJson, ToJson
structure Feeder where
  primarilyBusinessForProfit : Bool
  separateEntity : Bool
  allProfitToExemptClaimIsSoleGround : Bool
  exception : BusinessException
  deriving Repr, ToJson, FromJson
def feederDenial (ca : Bool) (x : Feeder) :=
  x.allProfitToExemptClaimIsSoleGround && x.exception == .none &&
    (x.primarilyBusinessForProfit || (ca && x.separateEntity))
def divertedProfit : Article "US:502" := ⟨direct (fun _ => true) (feederDenial false)⟩
def separateFeeder : Article "CA:23702" := ⟨direct (fun _ => true) (feederDenial true)⟩

structure Prior where
  formerCharity : Bool
  lostForLobbyingOrCampaign : Bool
  section501h5InPriorYear : Bool
  deriving Repr, ToJson, FromJson
def notWelfare (q : Prior) :=
  q.formerCharity && q.lostForLobbyingOrCampaign && !q.section501h5InPriorYear
def politicalLoss : Article "US:504" := ⟨direct (fun _ => true) notWelfare⟩
def noConversion : Article "CA:23704.6" := ⟨politicalLoss.rule⟩

inductive Entity where
  | titleOnly (singleExemptRecipient netPaid llcPassThrough : Bool)
  | charity (permittedExclusiveAndNoninuring lobbyingOK campaignIntervention sportsFacilities qualifiedSports dedicated : Bool)
  | welfare (civicOrLocalExclusivelyQualifying dedicated : Bool) (history : Prior)
  | agriculturalLaborHorticulture (cooperative24404Or5 positiveIRSFinding : Bool)
  | tradeBody (professionalFootballOnly nonprofitNoInurement : Bool)
  | social (substantiallyAllNonprofitNoInurement : Bool)
  | order (lodgeOrForLodge paysBenefits : Bool)
  | veba (permittedRecipientsBenefitsAndNoninuring section505 : Bool)
  | domesticLodge (domesticLodgeAndAllEarningsDevoted paysBenefits : Bool)
  | localTeachers (onlyLocal soleIncomeSources retirementOnly : Bool)
  | cemetery (membersOnlyOrNonprofitOrAuthorizedSolePurpose : Bool)
  | unemploymentTrust (writtenNondiscriminatoryAndSubBenefits : Bool)
  | employeePension (creationStamp : Nat) (employeesOnlyAndPlanQualified : Bool)
  | post (military otherQualifying total : Nat) (domesticNoninuringAndPermittedPurposes : Bool)
  | titleTrust (shareholders classes : Nat) (approvedOwnersRealtyAndDistributions llcPassThrough : Bool)
  | commonTreasury (religiousEachMemberIncludesNetAsDividend : Bool)
  | selfEmployedPlan (publicLaw87792 exempt17631 : Bool)
  | mobile (tenantsBuyingForConversion managesAfter : Bool)
  | pool (corporations : Nat) (qualifyingSelfInsuredUnder5005 : Bool)
  | publicFinance (publicBenefitParticipationCertificatesGovernment assetsDedicated : Bool)
  deriving Repr, ToJson, FromJson

def code : Entity → Nat
  | .titleOnly .. => 2 | .charity .. => 3 | .welfare .. => 4
  | .agriculturalLaborHorticulture .. => 5 | .tradeBody .. => 6
  | .social .. => 7 | .order .. => 8 | .veba .. => 9 | .domesticLodge .. => 10
  | .localTeachers .. => 11 | .cemetery .. => 13 | .unemploymentTrust .. => 17
  | .employeePension .. => 18 | .post .. => 19 | .titleTrust .. => 25
  | .commonTreasury .. => 101 | .selfEmployedPlan .. => 102
  | .mobile .. => 103 | .pool .. => 104 | .publicFinance .. => 105

def postQualifies (v q n : Nat) :=
  n > 0 && v+q ≤ n && 4*v ≥ 3*n && 40*(v+q) ≥ 39*n

def satisfies (ca : Bool) : Entity → Bool
  | .titleOnly single paid flow => single && paid && (!flow || ca)
  | .charity p l c sports exception dedicated =>
    p && l && !c && (!sports || exception) && (!ca || dedicated)
  | .welfare eligible dedicated rev => eligible && !notWelfare rev && (!ca || dedicated)
  | .agriculturalLaborHorticulture coop yes => !ca || !coop || yes
  | .tradeBody football clean => clean && (!ca || !football)
  | .social yes | .cemetery yes | .unemploymentTrust yes | .commonTreasury yes => yes
  | .order lodge benefit => lodge && benefit
  | .veba permitted nondiscriminatory => permitted && nondiscriminatory
  | .domesticLodge localPurpose benefit => localPurpose && !benefit
  | .localTeachers region sources clean => region && sources && clean
  | .employeePension date approved => date < 19590625 && approved
  | .post vet other n ok => ok && postQualifies vet other n
  | .titleTrust n cls ok flow => 0 < n && n ≤ 35 && cls == 1 && ok && (!flow || ca)
  | .selfEmployedPlan law exempt => ca && law && !exempt
  | .mobile purpose _ => ca && purpose
  | .pool n eligible => ca && n ≥ 3 && eligible
  | .publicFinance government devoted => ca && government && devoted

def llcFeeRelief : Entity → Bool
  | .titleOnly _ _ b | .titleTrust _ _ _ b => b
  | _ => false
def membership (n : Nat) :=
  direct (fun x => code x == n && satisfies true x)
    (fun x => ("category, subject to FTB determination or acknowledgment",llcFeeRelief x,
      if n == 18 then "no section 4979 last sentence" else if n == 101 then "net share is dividend" else ""))

def holding : Article "CA:23701h" := ⟨membership 2⟩
def nonprofit : Article "CA:23701d" := ⟨membership 3⟩
def league : Article "CA:23701f" := ⟨membership 4⟩
def workers : Article "CA:23701a" := ⟨membership 5⟩
def businessLeague : Article "CA:23701e" := ⟨membership 6⟩
def clubs : Article "CA:23701g" := ⟨membership 7⟩
def beneficialOrder : Article "CA:23701b" := ⟨membership 8⟩
def employeeSafety : Article "CA:23701i" := ⟨membership 9⟩
def domesticLodge : Article "CA:23701l" := ⟨membership 10⟩
def localPension : Article "CA:23701j" := ⟨membership 11⟩
def burial : Article "CA:23701c" := ⟨membership 13⟩
def unemployment : Article "CA:23701n" := ⟨membership 17⟩
def contributoryTrust : Article "CA:23701s" := ⟨membership 18⟩
def veteran : Article "CA:23701w" := ⟨membership 19⟩
def realtyTrust : Article "CA:23701x" := ⟨membership 25⟩
def treasury : Article "CA:23701k" := ⟨membership 101⟩
def keogh : Article "CA:23701p" := ⟨membership 102⟩
def park : Article "CA:23701v" := ⟨membership 103⟩
def safeguards : Article "CA:23701z" := ⟨membership 104⟩
def publicAssistance : Article "CA:23701u" := ⟨membership 105⟩

theorem contrary_criteria (b : Bool) :
    satisfies true (.order true b) ≠ satisfies true (.domesticLodge true b) := by
  cases b <;> decide

theorem no_sports_waiver_of_campaign (ca p l fail sports dedicated : Bool) :
    satisfies ca (.charity p l true fail sports dedicated) = false := by simp [satisfies]

theorem special_rules :
    satisfies false (.tradeBody true true) ∧ !satisfies true (.tradeBody true true) ∧
    satisfies true (.mobile true true) ∧ !satisfies true (.pool 2 true) ∧
    satisfies true (.post 30 9 40 true) ∧ !satisfies true (.post 30 8 40 true) := by decide +kernel

theorem limit_for_holding (n cls : Nat) (ok flow : Bool) :
    satisfies true (.titleTrust n cls ok flow) → n ≤ 35 ∧ cls = 1 := by
  simp [satisfies]; grind

inductive Levy where
  | realEstate | localUtility | salesUse | energy | emergencyPhone | unrelated | vehicles | other
  deriving DecidableEq

def financialUnion : Article "CA:23701y" :=
  ⟨direct (fun q : Bool × Levy => q.1) (fun q => q.2 == .other)⟩
def publicBank : Article "CA:23701aa" :=
  ⟨direct (fun qualifies57600 : Bool => qualifies57600)
    (fun _ => "state, county, municipal exemptions, including listed utility, sales, energy, telephone and vehicle taxes")⟩

theorem feeder_independent (x : Feeder) (other : !x.allProfitToExemptClaimIsSoleGround) :
    !feederDenial true x ∧ !feederDenial false x := by simp_all [feederDenial]

end TaxLaw.TaxExempt
