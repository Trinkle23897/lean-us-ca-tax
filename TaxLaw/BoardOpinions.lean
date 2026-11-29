import TaxLaw.RevenueAdministration
namespace TaxLaw.Construction
open SourceReading Procedure Merchants Lean
inductive Form where
 | formal | memorandum | summary
 deriving Repr,DecidableEq,ToJson,FromJson
structure Matter where
  appealAuthorityTransferredToOTA : Bool
  boeRetainedAuthority : Bool
  contextToBeVerified : Bool
  decision : Date
  disputedDollars : Nat
  consentCalendar : Bool
  disposition : Form
  adopted : Bool
  depublishedOverruledOrSuperseded : Bool
  separateOpinionValidlySubmitted : Bool
  section40ControlsNoOverride : Bool
  deriving Repr,ToJson,FromJson
def boardFor (m : Matter) :=
 meaningOfBoard m.appealAuthorityTransferredToOTA m.boeRetainedAuthority m.contextToBeVerified
def publication (m : Matter) := !m.consentCalendar && m.disputedDollars≥500000
def citable (m : Matter) :=
 m.adopted && m.disposition != .summary && !m.depublishedOverruledOrSuperseded
theorem public_but_not_precedent (m : Matter) (s : m.disposition = .summary)
 (d : m.disputedDollars≥500000) (a : !m.consentCalendar) :
 publication m ∧ citable m=false := by simp [publication,citable,s,d,a]
structure Posting where
  publicationDue : Option Date
  requiredComponents : List String
  samePublicationForSeparateOpinion : Bool
  citableBeforeBoard : Bool
  deriving Repr,DecidableEq,ToJson
def publishOpinion (m : Matter) : Posting :=
  let p := publication m
  ⟨if p then some (Examination.add 120 m.decision) else none,
    if p then ["facts","issues","law","analysis","disposition","members"] else [],
    p && m.disposition != .summary && m.separateOpinionValidlySubmitted,citable m⟩
structure Review where
  authority : Agency
  statusUnder40 : Option Posting
  deriving Repr,DecidableEq,ToJson
def requirements (m : Matter) : Except String Review :=
 if !m.decision.valid2025 then .error "Use an actual 2025 decision date."
 else
   let org := boardFor m
   .ok ⟨org,if org==.equalization && m.section40ControlsNoOverride
      then some (publishOpinion m) else none⟩
def exampleOpinion (value : Nat) (form : Form) (toOta : Bool) : Matter :=
 ⟨toOta,!toOta,false,⟨2025,11,20⟩,value,false,form,true,false,false,true⟩
def reports (due : Date) (topics : String) :=
  onFacts (fun sent : Date => (topics,due,decide (sent.stamp≤due.stamp)))
def filmReport (later : Bool) := onFacts (fun q : Date × Bool × Bool =>
  let (delivered,identificationPrevented,dividendPercentageNotPublished) := q
  let d : Date := if later then ⟨2023,5,1⟩ else ⟨2016,1,1⟩
  ("Economic and administrative report to committees and public.",d,decide (delivered.stamp≤d.stamp),
     identificationPrevented && dividendPercentageNotPublished))
def taxExpenditure (excludesGross legislativeFindingOfNoData : Bool) :=
 let flag := !(excludesGross && legislativeFindingOfNoData)
 (true,flag,flag,"Goals, indicators, data. Confidentiality under 7056.5 and 19542.")
theorem goals_required (finding : Bool) : (taxExpenditure true finding).1 := by rfl
def administrativeStudy : Article "CA:38" :=
  ⟨reports ⟨2004,11,1⟩ "FTB, BOE and EDD remittance and mail consolidation and recommendations."⟩
def film840 : Article "CA:38.7" :=
  ⟨filmReport false⟩
def film841 : Article "CA:38.7" :=
  ⟨filmReport false⟩
def filmLater : Article "CA:38.9" :=
  ⟨filmReport true⟩
def preservationReview : Article "CA:38.10" :=
  ⟨direct (fun y : Nat => 2021≤y && y<2027)
    (fun _ => "Annual joint review of historic credits under 17053.91 and 23691.")⟩
def opinions : Article "CA:40" :=
  ⟨direct Matter.section40ControlsNoOverride publishOpinion⟩
def evaluation : Article "CA:41" :=
  ⟨direct (fun q : Date × Bool × Bool × Bool => q.1.stamp≥20200101 && q.2.1)
  (fun (_introduced,_newPart10or11BenefitOrPart1Exemption,excludedIncome,noDataFound) => taxExpenditure excludedIncome noDataFound)⟩
end TaxLaw.Construction
