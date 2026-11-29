import TaxLaw.LocalMembers
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
inductive Track where | binding | optional | localFinal
 deriving Repr,DecidableEq,ToJson,FromJson
structure Referral where
 qualifiedFilerAndRequest : Bool
 countyRules1640And1641Confirmed : Bool
 path : Track
 assessed : Nat
 privilegedHousingType : Bool
 ownerOccupiedResidential : Bool
 assentAbove : Option Nat
 assessorAssents : Bool
 recommendation : Nat
 onRequestBoardAccepted : Option Bool
 directApplicationDaysFromMail : Option Nat
 taxpayerActionDaysBeforeTwoYears : Option Nat
 deriving Repr,ToJson,FromJson
def assentRequired (q : Referral) :=
 !q.ownerOccupiedResidential && q.assentAbove.any (q.assessed>·)
def accepts (q : Referral) :=
 q.qualifiedFilerAndRequest &&
 (q.path==.optional || q.privilegedHousingType || q.assessed≤500000) &&
 (!assentRequired q || q.assessorAssents)
def extraDays (count : Option Nat) := if count.any (·≤90) then 90 else 0
theorem home_needs_no_assent (q : Referral) (h : q.ownerOccupiedResidential) :
 assentRequired q=false := by simp [assentRequired,h]
structure PanelAction where
 withinOfficerRoute : Bool
 requiredValue : Option Nat
 officerDecisionFinal : Bool
 boardHearingDue : Bool
 addedDays : Nat
 deriving Repr,ToJson,DecidableEq
def panel (q : Referral) : Except String PanelAction := do
 if !q.countyRules1640And1641Confirmed then throw "先核对本县的议决及听证官权限"
 if !accepts q then return ⟨false,none,false,false,0⟩
 let accepted := q.path != .optional || q.onRequestBoardAccepted == some true
 let directHearing := q.path == .optional && q.onRequestBoardAccepted.isNone &&
   q.directApplicationDaysFromMail.any (·≤14)
 let hearing := directHearing || (q.path == .optional && q.onRequestBoardAccepted == some false)
 return ⟨true,if accepted then some q.recommendation else none, q.path==.localFinal,
          hearing, if directHearing then extraDays q.taxpayerActionDaysBeforeTwoYears else 0⟩
def track (optionUsed : Track) : Referral :=
 ⟨true,true,optionUsed,1250000,true,true,some 200000,false,1120000,none,some 14,some 90⟩
def mineralResolution (timelyRejectRequest boardAccepts : Bool) (assigned : Nat) :=
 (if timelyRejectRequest then none else some (60:Nat),
  if boardAccepts then some assigned else none, !boardAccepts)
def localOfficer : Article "CA:1636" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (qualified1624,appointed,lawJudgeContract) := q
    (qualified1624 && appointed) || lawJudgeContract)⟩
def atRequest : Article "CA:1637" :=
  ⟨onFacts accepts⟩
def legalCounsel : Article "CA:1638" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (applicantHasAttorney,assessorUsesCounsel) := q
    !assessorUsesCounsel || applicantHasAttorney)⟩
def recommend : Article "CA:1639" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (summaryToClerk,recommends,precedential) := q
    summaryToClerk && recommends && !precedential)⟩
def informBinding : Article "CA:1640" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (superseded,reportToBoth,tellsBinding) := q
    superseded || (reportToBoth && tellsBinding))⟩
def informAlternative : Article "CA:1640.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (countySelects,reportToBoth,tellsNonbindingAndFullRight) := q
    !countySelects || (reportToBoth && tellsNonbindingAndFullRight))⟩
def establish : Article "CA:1641" :=
  ⟨direct (fun q : Referral => q.path==.binding) panel⟩
def rehearing : Article "CA:1641.1" :=
  ⟨direct (fun q : Referral => q.path==.optional) panel⟩
def extended : Article "CA:1641.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Option Nat =>
    let (objected16244,request16411,taxpayerOrAgent,remaining) := q
    if taxpayerOrAgent && (objected16244 || request16411) then extraDays remaining else 0)⟩
def finalResolution : Article "CA:1641.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (jurisdiction1637,votes,fullMembership) := q
    jurisdiction1637 && votes≤fullMembership && votes*2>fullMembership)⟩
def mineralPanel : Article "CA:1642" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (miningOrMineral,allegedOneUnit,timelyInEach,counties) := q
    if miningOrMineral && allegedOneUnit && timelyInEach && counties>1 then some counties else none)⟩
def valueAndDivide : Article "CA:1643" :=
  ⟨onFacts (fun q : Bool × List Nat × Nat =>
    let (foundUnitary,allocated,total) := q
    !foundUnitary || allocated.sum==total)⟩
def transmitPanel : Article "CA:1644" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (copiesAll,daysAfter) := q
    copiesAll && daysAfter≤14)⟩
def resolvePanel : Article "CA:1645" :=
  ⟨onFacts (fun q : Option Nat × Bool × Nat =>
    let (writtenRejectAfterDays,acceptsRecommendation,assessment) := q
    mineralResolution (writtenRejectAfterDays.any (·≤30)) acceptsRecommendation assessment)⟩
def oneUnit : Article "CA:1645.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (oneOrMoreParcels,contiguous,economicUnit) := q
    oneOrMoreParcels && contiguous && economicUnit)⟩
end TaxLaw.CountyEqualization
