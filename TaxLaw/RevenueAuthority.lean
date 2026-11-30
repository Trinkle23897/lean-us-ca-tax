import TaxLaw.PublicTaxWarrants

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure ParallelAction where
  underCollectionChapter : Bool
  actor : Agency
  furtherRemediesInPart : List String
  deriving Repr, ToJson, FromJson
def preservedRemedies (actors : List Agency) (q : ParallelAction) :=
  if q.underCollectionChapter && actors.contains q.actor then some q.furtherRemediesInPart else none
def parallelRows (src : String) (actors : List Agency) (includesOfficers : Bool) (q : ParallelAction) : Plan Effect :=
  let preserved := preservedRemedies actors q
  let people := if includesOfficers then "the state or its officers" else "the state"
  ⟨src,[[clause q.underCollectionChapter False (.instruction "Remedies of the state under this chapter are cumulative."),
    clause preserved.isSome False (.instruction
      ("No election of exclusive remedy by " ++ people ++ ". Preserve " ++ String.intercalate ", " q.furtherRemediesInPart ++ "."))]]⟩
def forPeopleRows (src : String) (agency : Agency) (q : ParallelAction) : Plan Effect :=
  ⟨src,[directRow (q.underCollectionChapter && q.actor == agency) "May act for the people of California in this proceeding."]⟩
theorem multiple_remedies (actors : List Agency) (q : ParallelAction)
    (underChapter : q.underCollectionChapter) (covered : actors.contains q.actor) :
    preservedRemedies actors q = some q.furtherRemediesInPart := by
  unfold preservedRemedies
  rw [underChapter,covered]
  rfl

inductive RegulatoryPurpose where
  | administer | enforce | apply | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure RegulatoryAct where
  agency : Agency
  purpose : RegulatoryPurpose
  controllerFunction : Bool
  altersPublicSupplierServiceDirectlyOrIndirectly : Bool
  changeLimitedToSurcharge : Bool
  rulingOrRegulation : Bool
  deriving Repr, ToJson, FromJson
def officerCharged (src : String) (q : RegulatoryAct) :=
  q.agency == (if src == "41128" then Agency.department else .board) &&
    !(src == "8251" && q.controllerFunction)
def changesService (src : String) (q : RegulatoryAct) :=
  src == "41128" && q.altersPublicSupplierServiceDirectlyOrIndirectly && !q.changeLimitedToSurcharge
def allowedRegulation (src : String) (q : RegulatoryAct) :=
  officerCharged src q && !changesService src q &&
   (q.purpose == .administer || q.purpose == .enforce || (src == "38701" && q.purpose == .apply))
def administrationPower (src : String) (retro : Bool) (q : RegulatoryAct) : Plan Effect :=
  ⟨src,[[clause (officerCharged src q) False (.instruction "Enforce this part."),
    clause (allowedRegulation src q) False (.instruction "May prescribe, adopt and enforce rules and regulations for this purpose."),
    clause (officerCharged src q && retro && q.rulingOrRegulation) False
      (.instruction "May limit retroactive application of the ruling or regulation."),
    clause (changesService src q) False (.instruction "The department shall not alter these service terms by regulation."),
    clause (src == "8251" && q.controllerFunction) False (.instruction "Respect duties and powers vested in the Controller.")]]⟩
theorem public_phone_service :
    let r : RegulatoryAct := ⟨.department,.administer,false,true,false,true⟩
    allowedRegulation "41128" r = false ∧
    allowedRegulation "41128" {r with changeLimitedToSurcharge := true} := by decide +kernel

inductive Personnel where
  | accountant | auditor | investigator | assistant | clerk | appraiser | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive DelegatedWork where
  | hearings | prescribeRegulations | otherDutyImposedOnBoard | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Hiring where
  person : Personnel
  otherExpertOrClerical : Bool
  neededForAssignedFunctions : Bool
  work : DelegatedWork
  deriving Repr, ToJson, FromJson
def authorizedHire (openExperts appraiser : Bool) (h : Hiring) :=
  h.neededForAssignedFunctions && ([Personnel.accountant,.auditor,.investigator,.clerk].contains h.person ||
    (openExperts && h.otherExpertOrClerical) || (!openExperts && h.person == .assistant) ||
    (appraiser && h.person == .appraiser))
def delegateAllowed (src : String) (h : Hiring) :=
  ["30452","7052","38702"].contains src && (h.work == .hearings || h.work == .otherDutyImposedOnBoard ||
    (h.work == .prescribeRegulations && src != "30452"))
def officerHiringRows (src : String) (openExperts : Bool) (q : Hiring) : Plan Effect :=
  ⟨src,[[clause (authorizedHire openExperts (src == "38702") q) False (.instruction "Board may employ this necessary staff."),
         clause (delegateAllowed src q) False (.instruction "Board may designate a representative to perform this function.")]]⟩
theorem timber_expressly_covers_appraisers :
    let r : Hiring := ⟨.appraiser,false,true,.prescribeRegulations⟩
    authorizedHire false true r ∧ delegateAllowed "38702" r ∧
    authorizedHire false false r = false ∧ delegateAllowed "30452" r = false := by decide +kernel
end TaxLaw.StateProcedureLaw
