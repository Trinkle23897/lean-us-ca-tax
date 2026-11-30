import TaxLaw.ReadingEveryParagraph
import TaxLaw.ShareholderConsistency
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- One entry per §6031(b) statement. For each S corporation include
-- every §6037(b) statement required for its year ending with or within
-- the partnership year. These are counts of statements, not a union
-- of beneficial owners across different S corporations.
inductive BbaPartner where
 | individual | domesticC | foreignEquivalentC | deceasedPartnerEstate
 | smallCorporation (shareholderStatements : Nat) (allOwnersDisclosed : Bool)
 | partnership | trust | disregarded | nominee | other
 deriving Repr,DecidableEq,ToJson,FromJson

def extraStatements : BbaPartner → Nat
 | .smallCorporation n _ => n
 | _ => 0

def eligibleOwner : BbaPartner → Bool
 | .individual | .domesticC | .foreignEquivalentC | .deceasedPartnerEstate => true
 | .smallCorporation _ disclosedOwners => disclosedOwners
 | _ => false

structure AuditElection where
  partners : List BbaPartner
  elected : Bool
  timelyReturn : Bool
  allNamesAndRequiredOrPermittedAlternativeIds : Bool
  allNotifiedAsPrescribed : Bool
  deriving Repr,ToJson,FromJson

def ownerStatements (q : AuditElection) := (q.partners.map extraStatements).sum
def electionSize (q : AuditElection) := q.partners.length+ownerStatements q
def optedOut (q : AuditElection) :=
   q.elected && q.timelyReturn && !q.partners.isEmpty &&
     electionSize q≤100 && q.partners.all eligibleOwner &&
     q.allNamesAndRequiredOrPermittedAlternativeIds && q.allNotifiedAsPrescribed

theorem beyond_limit_stays_in (q : AuditElection) (h : 100<electionSize q) :
   optedOut q=false := by simp [optedOut,Nat.not_le.mpr h]

def oneOwnerMore (extra : Nat) : AuditElection :=
   ⟨[.smallCorporation (98+extra) true,.individual],true,true,true,true⟩
def noOptOut := {oneOwnerMore 0 with elected:=false}

theorem lookthrough_includes_entity :
   electionSize (oneOwnerMore 0)=100 ∧ optedOut (oneOwnerMore 0) ∧
   electionSize (oneOwnerMore 1)=101 ∧ ¬optedOut (oneOwnerMore 1) := by decide +kernel

-- Determine whether a representative is in place, and under whose
-- authority, without storing any identity information.
inductive Representation where
 | partnershipDesignated | selectedByService | serviceMaySelect
 deriving Repr,DecidableEq,ToJson

def representative (designated presence service : Bool) : Representation :=
  if designated && presence then .partnershipDesignated
  else if service then .selectedByService else .serviceMaySelect

inductive BbaEffect where
 | required (duty : String)
 | permitted (action : String)
 | status (satisfied : Bool)
 | count (amount : Nat)
 | representative (sourceOfAuthority : Representation)
 | due (nominal afterHolidays : Option California.Date)
 | arithmeticAssessment (cents : Nat)
 | bindsPartnershipAndPartners | doesNotBindPartnership
 | electOut | invalidCalendar
 | partYearRequired
 deriving Repr,DecidableEq,ToJson

-- For a §6222 case the owner, return and supplied K-1 fields refer
-- to a partner and partnership rather than a shareholder and corporation.
def related6222 (year : AuditElection) (s : K1Evidence) :=
   !optedOut year && s.ownershipAnyTimeInYear && s.itemSoClassifiedByRegulation

def applyMath6222 (year : AuditElection) (s : K1Evidence) (underpaymentForInconsistencyCents : Nat) :=
   related6222 year s && appearsDifferent s && !disclosed s && underpaymentForInconsistencyCents>0

theorem notification_blocks_math (year : AuditElection) (s : K1Evidence) (amount : Nat)
    (h : disclosed s) : applyMath6222 year s amount=false := by simp [applyMath6222,h]
end TaxLaw.HouseholdCreditsLaw
