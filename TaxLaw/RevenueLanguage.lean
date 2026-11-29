import TaxLaw.ReimbursementCredit
import TaxLaw.JointReturns
namespace TaxLaw.Construction
open SourceReading Procedure Merchants Lean
inductive Agency where
 | taxAndFee | appeals | equalization | verifyContext
 deriving Repr,DecidableEq,ToJson
def meaningOfBoard (transferredAppeal retained contrary : Bool) : Agency :=
 if contrary || (transferredAppeal && retained) then .verifyContext
 else if transferredAppeal then .appeals else if retained then .equalization else .taxAndFee
theorem retained (contrary : Bool) : meaningOfBoard false true contrary ≠ .taxAndFee := by
  cases contrary <;> decide
def delegate (deputy authorized expresslyPersonal : Bool) :=
 (deputy || authorized) && !expresslyPersonal
inductive Time where
 | past | present | future
 deriving DecidableEq
def includesTense (word caseTime : Time) :=
 word==caseTime || word==.present || (word==.future && caseTime==.present)
inductive LocalBody where
 | incorporatedCity | cityAndCounty | municipalCorporation | municipality | town | incorporatedTown
 | county | other
 deriving DecidableEq
def isCity (b : LocalBody) := b != .county && b != .other
def isCounty (b : LocalBody) := b==.cityAndCounty || b==.county
theorem joint_body : isCity .cityAndCounty ∧ isCounty .cityAndCounty := by decide
def isSpouse (legalMarriage recognizedRdp : Bool) := legalMarriage || recognizedRdp
theorem state_joint_needs_partner (x : Returns.Couple) (h : Returns.jointOK true x) :
 isSpouse x.spousesAtMeasurement x.rdpAtMeasurement := by
 simp [Returns.jointOK] at h
 simp [isSpouse]; grind
def mandatory (w : String) := if w=="shall" then some true else if w=="may" then some false else none
def registeredIncludes (registered certified : Bool) := registered || certified
def partnership (division : Nat) (specialOther actual llcOrDomesticForeignLLP : Bool) :=
 actual || (division==1 && !specialOther && llcOrDomesticForeignLLP)
def binds (statement : String) := direct (fun conditionEstablished : Bool => conditionEstablished)
    (fun _ => statement)
def codeName : Article "CA:1" :=
  ⟨Checkoff.shortName "Revenue and Taxation Code"⟩
def continues : Article "CA:2" :=
  ⟨binds "Substantially same existing statutory provisions continue. No new enactment."⟩
def officer : Article "CA:3" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
    (fun (_onEffectiveDateHeldUnderRepealedAct,_officeContinued) => "Retain former tenure.")⟩
def priorRight : Article "CA:4" :=
  ⟨direct (fun p : Bool × Bool => p.1 || p.2)
    (fun (_actionAlreadyBegun,_accrued) => "Preserve right or action. Conform procedure as far as possible.")⟩
def general : Article "CA:5" :=
  ⟨onFacts (fun contextRequiresOtherwise : Bool => !contextRequiresOtherwise)⟩
def headings : Article "CA:6" :=
  ⟨onFacts (fun p : String × String => let (_heading,scopeMeaningIntent) := p; scopeMeaningIntent)⟩
def agency : Article "CA:7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => delegate q.1 q.2.1 q.2.2)⟩
def writing : Article "CA:8" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
     let (ordinaryVisualRecord,english,requiredListedDocument) := q
     (ordinaryVisualRecord,requiredListedDocument && !(ordinaryVisualRecord && english)))⟩
def amendments : Article "CA:9" :=
  ⟨binds "Reference reaches present and later amendments and additions, subject to controlling context."⟩
def location : Article "CA:10" :=
  ⟨onFacts (fun q : Option String × Option String × String =>
    let (expressCode,expressSection,currentSection) := q
    (expressCode.getD "RTC",expressSection.getD currentSection))⟩
def tense : Article "CA:11" :=
  ⟨onFacts (fun q : Time × Time => includesTense q.1 q.2)⟩
def gender : Article "CA:12" :=
  ⟨binds "Masculine includes feminine and neuter."⟩
def domesticPartner : Article "CA:12.2" :=
  ⟨onFacts (fun q : Bool × Bool => isSpouse q.1 q.2)⟩
def number : Article "CA:13" :=
  ⟨Checkoff.shortName "Singular includes plural and conversely."⟩
def city : Article "CA:14" :=
  ⟨onFacts isCity⟩
def county : Article "CA:15" :=
  ⟨onFacts isCounty⟩
def obligation : Article "CA:16" :=
  ⟨onFacts mandatory⟩
def oath : Article "CA:17" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (sworn,affirmed,signedWritingUnderPenaltyOfPerjury) := q
   sworn || affirmed || signedWritingUnderPenaltyOfPerjury)⟩
def mark : Article "CA:18" :=
  ⟨onFacts (fun civilCodeCompliantMark : Bool => civilCodeCompliantMark)⟩
def person : Article "CA:19" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (division,personEstateTrustBusinessOrOrganization,trusteeReceiverExecutorAdministratorOrAssignee) := q
    personEstateTrustBusinessOrOrganization || (division==2 && trusteeReceiverExecutorAdministratorOrAssignee))⟩
def board : Article "CA:20" :=
  ⟨direct (fun p : Date × Bool × Bool × Bool => p.1.stamp≥20170701)
    (fun (_,appeal,boe,context) => meaningOfBoard appeal boe context)⟩
def boardItself : Article "CA:20.5" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1)
    (fun (_transferred15570_22,_contraryContext,director) => if director then "CDTFA director" else "CDTFA")⟩
def controller : Article "CA:21" :=
  ⟨Checkoff.shortName "State Controller"⟩
def auditor : Article "CA:22" :=
  ⟨direct (fun q : LocalBody => isCity q || isCounty q) (fun _ => "Chief accounting officer irrespective of title.")⟩
def assessee : Article "CA:23" :=
  ⟨onFacts (fun idOfPersonAssessedPropertyOrTax : Nat => idOfPersonAssessedPropertyOrTax)⟩
def partnershipScope : Article "CA:28.5" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool => partnership q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
def registered : Article "CA:36" :=
  ⟨onFacts (fun p : Bool × Bool => registeredIncludes p.1 p.2)⟩
end TaxLaw.Construction
