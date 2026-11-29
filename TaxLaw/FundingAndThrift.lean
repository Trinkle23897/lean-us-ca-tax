import TaxLaw.StateCatchUpAmendment
namespace TaxLaw.RetirementLaw
open Lean
/-- Two exact subparagraphs, not a general exemption from
    §4971 or state assessments. The API accepts arbitrary
    structural section/letter/number references. -/
structure FundingClause where
  federalSection : Nat
  subsection : String
  paragraph : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def negotiatedFunding : FundingClause := ⟨413,"b",6⟩
def otherFunding : FundingClause := ⟨413,"c",5⟩

def disregard (x : FundingClause) := x == negotiatedFunding || x == otherFunding

theorem only_two_clauses (x : FundingClause) (v : Bool) :
    some (disregard x) = some v ↔
      (v ↔ x.federalSection=413 ∧
        ((x.subsection="b" ∧ x.paragraph=6) ∨ (x.subsection="c" ∧ x.paragraph=5))) := by
  cases x; cases v <;> simp [disregard,negotiatedFunding,otherFunding] <;> grind

structure Multiple where
  csec : Bool
  collectiveAgreementFoundByLabor : Bool
  numberOfMaintainingEmployers : Nat
  thisEmployerParty : Bool
  thisEmployerMaintains : Bool
  deriving Repr, ToJson, FromJson

/-- This selects the order of allocation bases, leaving the
    reasonable dollar allocation and regulations to be checked.
    Under (b)(6) withdrawal liability is not a contribution. -/
def fundingFrom (x : Multiple) : Option FundingClause :=
  if !x.csec && x.collectiveAgreementFoundByLabor then
    if x.thisEmployerParty then some negotiatedFunding else none
  else if (x.csec || x.numberOfMaintainingEmployers>1) && x.thisEmployerMaintains then
    some otherFunding else none

def AllocationBy (x : Multiple) (c : FundingClause) :=
   (c=negotiatedFunding ∧ ¬x.csec ∧ x.collectiveAgreementFoundByLabor ∧ x.thisEmployerParty) ∨
   (c=otherFunding ∧ x.thisEmployerMaintains ∧
       (x.csec ∨ (¬x.collectiveAgreementFoundByLabor ∧ x.numberOfMaintainingEmployers>1)))

structure JointFunding where
  under : FundingClause
  delinquencyFirst : Bool
  liabilityForContributionsSecond : Bool
  explicitWithdrawalExclusionInClause : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def underFunding (ca : Bool) (x : Multiple) : Option JointFunding :=
  (fundingFrom x).bind (fun c =>
    if ca && disregard c then none else some ⟨c,true,true,c==negotiatedFunding⟩)

theorem delinquencies_first (ca : Bool) (x : Multiple) (v : Option JointFunding) :
    some (underFunding ca x) = some v ↔
      (v=none ∧ (ca ∨ ¬∃ c, AllocationBy x c)) ∨
      (¬ca ∧ ∃ a, v=some a ∧ AllocationBy x a.under ∧ a.delinquencyFirst ∧
       a.liabilityForContributionsSecond ∧
       (a.explicitWithdrawalExclusionInClause ↔ a.under=negotiatedFunding)) := by
  have rule (c : FundingClause) : fundingFrom x = some c ↔ AllocationBy x c := by
    simp [fundingFrom,AllocationBy];grind
  have excluded (c : FundingClause) (h : fundingFrom x=some c) : disregard c := by
    rw [rule] at h
    simp [disregard];grind [AllocationBy]
  simp only [underFunding,←rule,Option.some.injEq]
  cases h:fundingFrom x with
  | none => cases v <;> simp
  | some c =>
    have ex := excluded c h
    cases v with
    | none => cases ca <;> simp [ex]
    | some j =>
      cases j; cases ca <;> simp [ex]
      grind

deriving instance Repr,ToJson,FromJson for Pension.Thrift
structure FundElection where
  fund : Pension.Thrift
  employeeOrMemberCashElectionUnderTitle5 : Bool
  sectionRequirementsMet : Bool
  deriving Repr, ToJson, FromJson

structure TreatmentTSP where
  trust401aExempt501aIncludingPayments : Bool
  safeFromReceiptByCashElectionAlone : Nat
  exemptFrom401kAndMatchingNondiscrimination : Bool
  payExcludedFromSocialSecurityWagesByJ1 : Bool
  allowExternalLawToChangeTitle26Treatment : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Amount shielded *merely by reason of* the election. This
    does not decide whether an actual contribution is excludable.
    Title 5 definitions of employee, member and fund are inputs. -/
def thriftApplies (ca : Bool) (x : FundElection) : Option TreatmentTSP :=
  if x.fund.fundUnderTitle5 && !(ca && x.fund.override) then
    some ⟨true,if x.employeeOrMemberCashElectionUnderTitle5 then Pension.fund x.fund else 0,
         x.sectionRequirementsMet,false,false⟩
  else none

def CoveredTSP (ca : Bool) (x : FundElection) :=
  x.fund.fundUnderTitle5 ∧ (ca → ¬x.fund.override)
def FundTax (x : FundElection) (t : TreatmentTSP) :=
  t.trust401aExempt501aIncludingPayments ∧
  t.safeFromReceiptByCashElectionAlone =
    (if x.fund.qualifies401k4B ∧ x.employeeOrMemberCashElectionUnderTitle5
      then min x.fund.contribution x.fund.limit402e3 else 0) ∧
  (t.exemptFrom401kAndMatchingNondiscrimination ↔ x.sectionRequirementsMet) ∧
  ¬t.payExcludedFromSocialSecurityWagesByJ1 ∧ ¬t.allowExternalLawToChangeTitle26Treatment

theorem title_five_cash_election (ca : Bool) (x : FundElection) (v : Option TreatmentTSP) :
    some (thriftApplies ca x) = some v ↔
      (¬CoveredTSP ca x ∧ v=none) ∨
      (CoveredTSP ca x ∧ ∃ r, v=some r ∧ FundTax x r) := by
  cases v with
  | none => simp [CoveredTSP,thriftApplies]
  | some t => cases t; simp [thriftApplies,CoveredTSP,FundTax,Pension.fund]; grind

deriving instance DecidableEq for TrusteeDuties,OnStatement

def selectedTSP : FundElection := ⟨⟨true,false,24000,true,23500⟩,true,true⟩
end TaxLaw.RetirementLaw
