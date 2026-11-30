import TaxLaw.ParagraphJudgments
import TaxLaw.GroupReturn
import TaxLaw.SignsAndPlace
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (GroupItem GroupLine GroupKind)

structure ForeignIndividual where
  nonresident17015 : Bool
  usCitizen : Bool
  usResident7701 : Bool
  eligibleAndIssuedSSNorITIN : Bool
  obtainedItSubsequently : Bool
  deriving Repr, ToJson, FromJson

def nonresidentAlien (a : ForeignIndividual) :=
   a.nonresident17015 && !a.usCitizen && !a.usResident7701

def identification (beginYear : Nat) (a : ForeignIndividual) (prescribed only6109h : Bool) :=
   ReturnsData.ssnOrITIN ⟨prescribed,only6109h,beginYear≥2021 && nonresidentAlien a,
       a.eligibleAndIssuedSSNorITIN⟩

theorem number_exception (a : ForeignIndividual) (p s : Bool) (year : Nat)
    (recent : year≥2021) (alien : nonresidentAlien a) (missing : ¬a.eligibleAndIssuedSSNorITIN) :
    identification year a p s=false := by
  simp [identification,ReturnsData.ssnOrITIN,recent,alien,missing]

inductive Participation where
 | directPartner | sCorporationShareholder
 | limitedLiabilityCompanyInterest | registeredLLPInterest | foreignLLPInterest
 | compensatedCorporationDirector | servicesForTaxpayer
 deriving Repr, ToJson, FromJson, DecidableEq

def groupKind : Participation → GroupKind
 | .compensatedCorporationDirector => .director
 | .servicesForTaxpayer => .alienService
 | _ => .partnershipSOrLLC

def limitedLiabilityInterest (s : Participation) :=
   s == .limitedLiabilityCompanyInterest || s == .registeredLLPInterest || s == .foreignLLPInterest

structure GroupFacts where
  year : Nat
  individualOrIndividualGrantor : Bool
  fullYearNonresident : Bool
  memberAndEntityProperlyElected : Bool
  filedAlready : Bool
  otherPositiveCaliforniaIncomeOffGroup : Bool
  directInterestAndSeparateReturnForEachTier : Bool
  role : Participation
  classifiedAsPartnership : Bool
  entityBusinessOrSourceInState : Bool
  paidForCaliforniaServices : Bool
  taxpayerFilesOrAuthorizedAgent : Bool
  foreignStatus : ForeignIndividual
  uses18624d2AndPublication1067For18537g : Bool
  shareOrServiceIncome : Nat
  eligibleChapter5EarnedDeductions : Nat
  certifiedNoOtherEarnedIncome : Bool
  creditFromEntity : Nat
  withheld19002 : Nat
  otherQualifyingGroupItemsSamePerson : List GroupItem
  deriving Repr, ToJson, FromJson

def commonMember (m : GroupFacts) :=
   m.individualOrIndividualGrantor && m.fullYearNonresident && m.memberAndEntityProperlyElected &&
      !m.otherPositiveCaliforniaIncomeOffGroup

def forGroup (m : GroupFacts) : GroupKind → Bool
 | .partnershipSOrLLC => commonMember m && groupKind m.role == .partnershipSOrLLC &&
    m.directInterestAndSeparateReturnForEachTier && m.entityBusinessOrSourceInState &&
      (m.role == .sCorporationShareholder || m.classifiedAsPartnership)
 | .director => commonMember m && m.role == .compensatedCorporationDirector && m.paidForCaliforniaServices
 | .alienService => commonMember m && m.role == .servicesForTaxpayer &&
     m.year≥2021 && m.paidForCaliforniaServices && m.taxpayerFilesOrAuthorizedAgent &&
     nonresidentAlien m.foreignStatus && m.uses18624d2AndPublication1067For18537g

def currentItem (m : GroupFacts) : GroupItem :=
  let k := groupKind m.role
  ⟨k,m.shareOrServiceIncome,
    if k == .partnershipSOrLLC && m.certifiedNoOtherEarnedIncome then m.eligibleChapter5EarnedDeductions else 0,
    m.certifiedNoOtherEarnedIncome,
    if k == .partnershipSOrLLC then m.creditFromEntity else 0,
    if k == .alienService then m.withheld19002 else 0,
    m.foreignStatus.eligibleAndIssuedSSNorITIN⟩

-- §18537(g) names (f). The captured §18624, amended by 2026 ch. 236,
-- instead defines the term in (d)(2). Make the bridge an explicit finding.
def groupTax2025 (m : GroupFacts) (k : GroupKind) : Option Returns.GroupTax :=
  if m.year == 2025 && forGroup m k then
    (Returns.grouped ⟨true,currentItem m :: m.otherQualifyingGroupItemsSamePerson⟩).toOption
  else none

theorem unresolved_reference (m : GroupFacts)
    (h : ¬m.uses18624d2AndPublication1067For18537g) :
   groupTax2025 m .alienService=none := by simp [groupTax2025,forGroup,h]

theorem positive_outside_ends_election (m : GroupFacts) (k : GroupKind)
    (h : m.otherPositiveCaliforniaIncomeOffGroup) :
   groupTax2025 m k=none := by cases k <;> simp [groupTax2025,forGroup,commonMember,h]

def nraWorker : ForeignIndividual := ⟨true,false,false,false,false⟩
def mixedGroups (earned : Nat) : GroupFacts :=
  ⟨2025,true,true,true,true,false,true,.limitedLiabilityCompanyInterest,true,true,true,true,
   nraWorker,false,earned,0,false,0,0,[⟨.director,320000,0,false,0,0,true⟩]⟩
def serviceOnly (denotationConfirmed : Bool) :=
   {mixedGroups 18000 with
     role:=.servicesForTaxpayer,otherQualifyingGroupItemsSamePerson:=[],
     uses18624d2AndPublication1067For18537g:=denotationConfirmed,withheld19002:=1260}
def directorFacts := {mixedGroups 700000 with role:=.compensatedCorporationDirector}

theorem million_across_different_groups :
   (groupTax2025 (mixedGroups 680000) .partnershipSOrLLC).map (·.totalBehavioralCents)=some 0 ∧
   (groupTax2025 (mixedGroups 680001) .partnershipSOrLLC).map
     (fun t => (t.totalBehavioralCents,t.individualBehavioralCentsOnSameBase)) = some (1000001,1) ∧
   (groupTax2025 (serviceOnly false) .alienService)=none ∧
   (groupTax2025 (serviceOnly true) .alienService).map (·.lines) =
     some [⟨18000,2214000,0,1260,true⟩] := by decide +kernel
end TaxLaw.CodeConstructionLaw
