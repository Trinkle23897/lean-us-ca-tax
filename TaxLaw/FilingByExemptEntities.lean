import TaxLaw.ExemptReturnsTogether
namespace TaxLaw.EntityIncomeLaw
open Lean
structure UnrelatedFiler where
   exemptArticleOne : Bool
   hasArticleTwoIncome : Bool
   educationIRA23712 : Bool
   unrelatedGross : Nat
   deriving Repr,ToJson,FromJson

structure FilingDuty where
   dueMonthAfterClose : Nat
   day : Nat
   officerSignsUnderPenaltyOfPerjuryOnFTBForm : Bool
   reportActivitiesAndPay23731On23732Base : Bool
   form109InstructionsGrossThreshold : Option Bool
   deriving Repr,ToJson,DecidableEq

/-- The duty under the text of the statute and the numerical test
    in the instructions are separate questions. At exactly $1,000
    the FTB publications give differing instructions. -/
def article2Return (x : UnrelatedFiler) : Option FilingDuty :=
   if x.exemptArticleOne && x.hasArticleTwoIncome then
       some ⟨if x.educationIRA23712 then 4 else 5,15,true,true,TaxExempt.needs109 x.unrelatedGross⟩
   else none

theorem due_date_and_signer (x : UnrelatedFiler) (a : FilingDuty) :
   article2Return x=some a ↔ x.exemptArticleOne ∧ x.hasArticleTwoIncome ∧
       a.day=15 ∧ a.dueMonthAfterClose=(if x.educationIRA23712 then 4 else 5) ∧
       a.officerSignsUnderPenaltyOfPerjuryOnFTBForm ∧ a.reportActivitiesAndPay23731On23732Base ∧
       a.form109InstructionsGrossThreshold=
           (if x.unrelatedGross<1000 then some false else if x.unrelatedGross>1000 then some true else none) := by
   cases a; simp [article2Return,TaxExempt.needs109];grind

structure StatementQuery where
    exempt23772a : Bool
    religiousRefusalFromSincereBelief : Bool
    exceptedChurchAuxiliaryConventionOrReligiousOrder : Bool
    deriving Repr,ToJson,FromJson

structure PossibleDemand where
    mayRequireNameAddressActivitiesSourcesAndFederalProvision : Bool
    dueMonthAfterClose : Nat
    day : Nat
    notarizedLetterheadSubstituteForUBIVerificationOnly : Bool
    mayRequireGrossAndAssetsOnUsualStatement : Bool
    deriving Repr,ToJson,DecidableEq

def statementRules (x : StatementQuery) : Option PossibleDemand :=
    if x.exempt23772a then some ⟨true,5,15,x.religiousRefusalFromSincereBelief,
        !x.exceptedChurchAuxiliaryConventionOrReligiousOrder⟩ else none

theorem religious_alternative (x : StatementQuery) (a : PossibleDemand) :
    statementRules x=some a ↔ x.exempt23772a ∧ a.mayRequireNameAddressActivitiesSourcesAndFederalProvision ∧
       a.dueMonthAfterClose=5 ∧ a.day=15 ∧
       a.notarizedLetterheadSubstituteForUBIVerificationOnly=x.religiousRefusalFromSincereBelief ∧
       (a.mayRequireGrossAndAssetsOnUsualStatement ↔ ¬x.exceptedChurchAuxiliaryConventionOrReligiousOrder) := by
    cases a; simp [statementRules];grind

structure Noncompliance where
   exemptArticle1 : Bool
   domesticCorp : Option Bool
   endOfTwelfthMonthPassed : Bool
   missedReturn23772OrStatement23774 : Bool
   unpaid23703Or23772 : Bool
   missedAnyRequiredChapterReturnOrPart11Or10_2Amount : Bool
   amendmentForNewName : Bool
   failure19504 : Bool
   activitiesOutsideGrant : Bool
   deriving Repr,ToJson,FromJson

inductive PowerRule where
   | neither | maySuspend | mayForfeitInCalifornia
   deriving Repr,ToJson,DecidableEq

def mayRestrict (q : Noncompliance) :=
    q.exemptArticle1 && q.endOfTwelfthMonthPassed &&
        (q.missedReturn23772OrStatement23774 || q.unpaid23703Or23772)

def powersByOrigin : Option Bool → PowerRule
   | some true => .maySuspend
   | some false => .mayForfeitInCalifornia
   | none => .neither

def corporatePowers (q : Noncompliance) :=
   if mayRestrict q && !q.amendmentForNewName then powersByOrigin q.domesticCorp else .neither

theorem suspension_or_forfeiture (q : Noncompliance) (v : PowerRule) :
    some (corporatePowers q)=some v ↔
     (v = .maySuspend ↔ q.domesticCorp=some true ∧ q.exemptArticle1 ∧ q.endOfTwelfthMonthPassed ∧
       (q.missedReturn23772OrStatement23774 ∨ q.unpaid23703Or23772) ∧ ¬q.amendmentForNewName) ∧
     (v = .mayForfeitInCalifornia ↔ q.domesticCorp=some false ∧ q.exemptArticle1 ∧ q.endOfTwelfthMonthPassed ∧
       (q.missedReturn23772OrStatement23774 ∨ q.unpaid23703Or23772) ∧ ¬q.amendmentForNewName) := by
    cases v <;> simp [corporatePowers,powersByOrigin,mayRestrict] <;> grind

def authorityToRevoke (q : Noncompliance) :=
   q.exemptArticle1 && (q.activitiesOutsideGrant || q.failure19504 ||
     (q.endOfTwelfthMonthPassed && q.missedAnyRequiredChapterReturnOrPart11Or10_2Amount))

theorem revocation_discretion (q : Noncompliance) (v : Bool) :
   some (authorityToRevoke q)=some v ↔
     (v ↔ q.exemptArticle1 ∧
       ((q.endOfTwelfthMonthPassed ∧ q.missedAnyRequiredChapterReturnOrPart11Or10_2Amount) ∨
          q.failure19504 ∨ q.activitiesOutsideGrant)) := by
    simp [authorityToRevoke];grind

def inArrears (domestic : Bool) : Noncompliance :=
    ⟨true,some domestic,true,true,false,true,false,false,false⟩
end TaxLaw.EntityIncomeLaw
