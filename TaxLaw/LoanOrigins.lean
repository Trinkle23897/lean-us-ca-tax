import TaxLaw.ExemptSettlement
import TaxLaw.DebtReturn
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation

-- One loan, individual debtor. School, private loan and exempt
-- organization mean the referenced legal categories, established
-- separately. Funding agreements require funds actually provided.
inductive MadeBy where
 | usInstrument | stateTerritoryDistrictOrSubdivision | publicBenefitEntity
 | school170 | exempt501a | other
 deriving Repr, FromJson, ToJson, DecidableEq
inductive Supporter where | government | publicBenefit108 | school25A | privateLender140 | other
 deriving Repr, FromJson, ToJson, DecidableEq

structure CollegeDebt where
 maker : MadeBy
 hospitalTransferAndDeemedPublicEmployees : Bool := false
 taxExempt501c3 : Bool := false
 assistanceToAttendSchool170 : Bool := true
 fundingAgreement : Supporter := .other
 needOccupationOrArea : Bool := false
 forOrUnderExemptCharityOrGovernment : Bool := false
 refinanceAttendanceLoan : Bool := false
 privateEducationLoan140 : Bool := false
 expresslyForPostsecondaryExpenses : Bool := true
 additionalBackingByGovernmentOrSchool25A : Bool := false
 deriving Repr, FromJson, ToJson

def needed (x : CollegeDebt) := x.needOccupationOrArea && x.forOrUnderExemptCharityOrGovernment
def refinancing (x : CollegeDebt) := x.refinanceAttendanceLoan && needed x &&
   (x.maker == .school170 || x.maker == .exempt501a)
def qualifyingLender (x : CollegeDebt) : Bool := match x.maker with
 | .usInstrument | .stateTerritoryDistrictOrSubdivision => true
 | .publicBenefitEntity => x.taxExempt501c3 && x.hospitalTransferAndDeemedPublicEmployees
 | .school170 => needed x || x.fundingAgreement == .government || x.fundingAgreement == .publicBenefit108
 | _ => false

def student108 (x : CollegeDebt) :=
 (qualifyingLender x && x.assistanceToAttendSchool170) || refinancing x
def publiclyBacked (x : CollegeDebt) :=
 x.maker == .usInstrument || x.maker == .stateTerritoryDistrictOrSubdivision ||
   x.additionalBackingByGovernmentOrSchool25A
def rescueLoan (x : CollegeDebt) : Loan :=
 if x.privateEducationLoan140 then .privateEducation140 true
 else if x.expresslyForPostsecondaryExpenses && publiclyBacked x
     then .expressPostsecondaryGovernmentOrEligibleSchool
 else if x.maker == .school170 && (needed x ||
          [Supporter.government,.school25A,.privateLender140].contains x.fundingAgreement)
     then .eligibleEducationAssistanceAgreement
 else if refinancing x then .charitableRefinancingUnderServiceProgram else .other

abbrev Unmet (x : CollegeDebt) : Prop := x.needOccupationOrArea ∧ x.forOrUnderExemptCharityOrGovernment
abbrev Refinances (x : CollegeDebt) : Prop :=
 Unmet x ∧ (x.maker=.school170 ∨ x.maker=.exempt501a) ∧ x.refinanceAttendanceLoan
def ForService (x : CollegeDebt) : Prop :=
 Refinances x ∨ x.assistanceToAttendSchool170 ∧
 (x.maker=.usInstrument ∨ x.maker=.stateTerritoryDistrictOrSubdivision ∨
  (x.maker=.publicBenefitEntity ∧ x.hospitalTransferAndDeemedPublicEmployees ∧ x.taxExempt501c3) ∨
  (x.maker=.school170 ∧ (Unmet x ∨ x.fundingAgreement=.government ∨ x.fundingAgreement=.publicBenefit108)))
def Rescue (x : CollegeDebt) : Prop :=
 Refinances x ∨ (x.privateEducationLoan140 ∨
   x.expresslyForPostsecondaryExpenses ∧ (x.maker=.usInstrument ∨ x.maker=.stateTerritoryDistrictOrSubdivision ∨
    x.additionalBackingByGovernmentOrSchool25A) ∨
   x.maker=.school170 ∧ (Unmet x ∨ x.fundingAgreement∈[.government,.school25A,.privateLender140]))

theorem service_loan (x : CollegeDebt) (v : Bool) :
 some (student108 x)=some v ↔ (v=true ↔ ForService x) := by
 have e (u : Bool) : u=v ↔ (v=true ↔ u=true) := by cases u <;> cases v <;> simp
 cases h : x.maker <;> simp [e,student108,qualifyingLender,refinancing,needed,h,ForService,Refinances,Unmet] <;> grind
def coveredRescue (x : CollegeDebt) := rescueLoan x != .other
theorem relief_loan (x : CollegeDebt) (v : Bool) :
 some (coveredRescue x)=some v ↔ (v=true ↔ Rescue x) := by
 have e (u : Bool) : u=v ↔ (v=true ↔ u=true) := by cases u <;> cases v <;> simp
 simp [e,coveredRescue,rescueLoan,Rescue,publiclyBacked,Refinances,refinancing,needed,Unmet]
 grind
theorem loan_real (x : CollegeDebt) : rescueLoan x ≠ .privateEducation140 false := by
 unfold rescueLoan
 grind

def refinanceExample : CollegeDebt :=
 { maker:=.exempt501a,refinanceAttendanceLoan:=true,needOccupationOrArea:=true,
   forOrUnderExemptCharityOrGovernment:=true }
def hospitalLoan : CollegeDebt :=
 {maker:=.publicBenefitEntity,taxExempt501c3:=true,hospitalTransferAndDeemedPublicEmployees:=true}
end TaxLaw.ExclusionLaw
