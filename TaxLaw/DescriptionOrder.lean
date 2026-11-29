import TaxLaw.BusinessProperty
namespace TaxLaw.EscapeRoll
open SourceReading Procedure Merchants Lean
inductive Recipient where | none | ownerOrAgent | possessor
 deriving DecidableEq
def requireSurvey (hasDescription ownerOrAgentLocated : Bool) : Recipient :=
 if hasDescription then .none else if ownerOrAgentLocated then .ownerOrAgent else .possessor
def summonedBy (neglected : Bool) (daysAfterRequest : Nat) (served : Option Date) :=
 let required := neglected && daysAfterRequest>10
 (required,if required then served.map (California.Statute.plusDays 5) else none)
def refusalCase (written refusedRecords falseName willfulNameRefusal corporation convicted : Bool) (days : Nat) :=
 let offense := written && (refusedRecords || falseName || willfulNameRefusal)
 (offense, if offense && corporation && convicted then 200 * (min 100 days) else 0)
theorem additional_fine (r i n w c v : Bool) (days : Nat) :
 (refusalCase r i n w c v days).2 ≤ 20000 := by simp [refusalCase]; grind
theorem serve_in_time (n : Nat) (h : n≤10) (d : Option Date) : summonedBy true n d = (false,none) := by
 simp [summonedBy,Nat.not_lt.mpr h]
def countyOath : Article "CA:453" :=
  ⟨direct (fun foundInCounty : Bool => foundInCounty)
   (fun _ => "Assessor may require sworn identity, place of residence or business and taxable ownership.")⟩
def testimony : Article "CA:454" :=
  ⟨onFacts (fun q : Bool × Bool × String × String =>
    let (coveredStatement,personFound,placeOfService,compelledPlace) := q
    coveredStatement && personFound && placeOfService==compelledPlace)⟩
def cannotCombine : Article "CA:455" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (anyTaxDefault,revertedAcreageMapActAndLocal) := q
    anyTaxDefault && !revertedAcreageMapActAndLocal)⟩
def requestLand : Article "CA:456" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (alreadyLocatable,ownerOrAgentFound) := q
    requireSurvey alreadyLocatable ownerOrAgentFound)⟩
def mustCite : Article "CA:457" :=
  ⟨onFacts (fun q : Bool × Nat × Option Date =>
    let (neglect,elapsedDays,service) := q
    summonedBy neglect elapsedDays service)⟩
def parcelLimit : Article "CA:458" :=
  ⟨direct (fun courtFindsSurveyNeeded : Bool => courtFindsSurveyNeeded)
    (fun _ => "Order county surveyor in open court to survey, locate and describe parcels of at most 640 acres.")⟩
def surveyLien : Article "CA:459" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (surveyCost,courtApproved) := q
    (surveyCost, if courtApproved then surveyCost else 0))⟩
def additionalAgency : Article "CA:459.5" :=
  ⟨CivicProperty.institution "Neglect as to any taxing agency, even one with its own tax system, brings §§457 through 459 into effect."⟩
def estimateAbsent : Article "CA:460" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unknownOrAbsent,listedByAnother) := q
    unknownOrAbsent && !listedByAnother)⟩
def falseStatement : Article "CA:461" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (willful,knownFalse,unswornAuthorizedOrRequiredTaxBasis) := q
    willful && knownFalse && unswornAuthorizedOrRequiredTaxBasis)⟩
def refusal : Article "CA:462" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat =>
    let (written,refusedRecords,wrongName,nameRefusalWillful,corporation,convicted,days) := q
    refusalCase written refusedRecords wrongName nameRefusalWillful corporation convicted days)⟩
def conveyance : Article "CA:467" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (agencyDeededInYear,ownedPriorLienAndWrittenSale,year) := q
    if agencyDeededInYear || ownedPriorLienAndWrittenSale then some (California.Date.mk year 3 20) else none)⟩
def courtOrderAvailable : Article "CA:468" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (requested,requiredInfoOrRecords,failed) := q
    requested && requiredInfoOrRecords && failed)⟩
end TaxLaw.EscapeRoll
