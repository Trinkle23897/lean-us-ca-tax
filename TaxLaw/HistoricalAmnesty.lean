import TaxLaw.RemissionSurcharge
import TaxLaw.AmnestyFollowupDay
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure Merchants
deriving instance Repr, FromJson, ToJson for TraderRights.Program,TraderRights.PastDue

/-- Historical statutory program. An alternative interval must in fact
    have been authorized. In the FTB case the investigation facts refer
    to February 1, 2005 and the plan exception includes no willful neglect. -/
inductive Amnesty where
  | taxpayer (part1 personalOrCorporation : Bool)
  | enrollment (q : TraderRights.Program)
  | deficiency (afterProgram qualifyingReturn otherwiseEligibleOmission : Bool)
       (period : Date) (difference ordinaryPenalty : Nat)
  | surcharge (p : TraderRights.PastDue)
  | paid (amnestyReturn : Bool) (filed creditedOrReturned : Date)
  | guidance (feasibleAndPractical : Bool)
  | inform (feasibleWrittenNotice similarFTBProgram : Bool)
  deriving Repr, ToJson, FromJson

inductive AmnestyResult where
  | outside | administerSalesProgram | administerIncomeProgram
  | window (withinTermAndPeriod : Bool) (a b followUpBy : Date)
  | unpaidOnly (amountWaived : Nat) (noProsecutionForCoveredViolation incomeRefundClaimBar : Bool)
  | revocationAndImmediatelyDue
  | enrolled (requirementsMet planDefaults : Bool)
  | laterDifferenceWaiversSurvive (tax : Nat) (salesPenalty : Option Nat) (salesLastDay : Option Date)
  | protectedByExistingPlan (covered : Bool)
  | additionalOutsideOrdinaryDeficiency (cents : Nat) (claimedFTBErrorException : Bool)
  | no19340Interest
  | issueFormsAndInstructions (referenceToMissing19735cOpen : Bool)
  | mayIssueFTBGuidanceWithoutChapter3point5
  | publicizeAmnesty (coordinateWithFTB : Bool)
  | identifyAndNotifyErrorsAloneDoNotAbate (publicizeIncreasedPenalties sendWrittenNotice : Bool)
  deriving Repr, DecidableEq, ToJson

def salesOrIncomeAmnesty (k : String) : ProcedureRule Amnesty AmnestyResult
  | .taxpayer sales income => do
    guard (k=="7070" || k=="19730")
    if k="7070" then return .onlyWhen sales .outside .administerSalesProgram
    return .onlyWhen income .outside .administerIncomeProgram
  | .enrollment q => do
    let income := ["19731","19732","19733"].contains k
    let (a,b) := interval q
    guard ([q.periodBegan,q.application,q.returnsCompletedBy,
      q.allTaxesAndInterestIncludingApplicableProposalPaidOrInstallmentRequestedBy,a,b].all (·.valid) &&
      a.stamp≤b.stamp && b.stamp≤20050630)
    if k="7071" || k="19731" then
      return .onlyWhen true .outside (.window (inWindow q) a b (StateProcedureLaw.amnestyFollowup b))
    if k="7073" || k="19733" then
      return .onlyWhen true .outside (.enrolled (canApply income q) (failedPlan q))
    guard (k=="7072" || k=="19732")
    let waive := q.eligibleUnpaidPenalty + (if income then q.eligibleUnpaidFee else 0)
    return ⟨protectedAmount income q,failedPlan q,.outside,.unpaidOnly waive true income,.revocationAndImmediatelyDue⟩
  | .deficiency afterAmnesty filed otherwiseEligible period tax penalty => do
    guard ((k=="7073" || k=="19733") && period.valid && period.year<2003)
    let sales := k=="7073"
    return ⟨afterAmnesty && (filed || (sales && otherwiseEligible)),sales,.outside,
      .laterDifferenceWaiversSurvive tax none none,
      .laterDifferenceWaiversSurvive tax (some (2*penalty)) (some (months (quarterDue period) 120))⟩
  | .surcharge p => do
    let income := k=="19738" || k=="19777.5"
    if k="19738" || k="7075" then
      return .onlyWhen true .outside (.protectedByExistingPlan (existing income p))
    guard (k=="7074" || k=="19777.5")
    return .onlyWhen p.amnestyWasAvailable .outside
      (.additionalOutsideOrdinaryDeficiency (surcharge income p) (income && p.ftbClaimsPenaltyCalculationError))
  | .paid programReturn filed returned => do
    guard (k=="19734" && filed.valid && returned.valid && filed.stamp≤returned.stamp)
    return .onlyWhen (programReturn && withinDays (civilDay filed) 180 (civilDay returned))
      .outside .no19340Interest
  | .guidance feasible => do
    guard (k=="amnesty7076" || k=="19735")
    return .onlyWhen (k=="19735") (.issueFormsAndInstructions feasible) .mayIssueFTBGuidanceWithoutChapter3point5
  | .inform feasible other => do
    if k="7077" then return .onlyWhen true .outside (.publicizeAmnesty other)
    guard (k=="7078" || k=="19736")
    return .onlyWhen (k=="19736" || feasible) .outside
      (.identifyAndNotifyErrorsAloneDoNotAbate (k=="19736") feasible)

def earlierEnrollment (year : Nat) : Amnesty :=
  .enrollment ⟨⟨2002,10,1⟩,none,⟨year,3,11⟩,true,false,false,false,
     ⟨year,5,12⟩,⟨year,5,23⟩,false,false,false,false,54000,9000⟩
def olderPlan (withinPlan : Bool) :=
  Amnesty.surcharge ⟨true,false,false,true,withinPlan,false,83500,true⟩

theorem penalties_and_fees_differ :
    resolve (salesOrIncomeAmnesty "7072") (earlierEnrollment 2005)=some (.unpaidOnly 54000 true false) ∧
    resolve (salesOrIncomeAmnesty "19732") (earlierEnrollment 2005)=some (.unpaidOnly 63000 true true) ∧
    resolve (salesOrIncomeAmnesty "19732") (earlierEnrollment 2025)=some .outside ∧
    resolve (salesOrIncomeAmnesty "7072") (earlierEnrollment 2025)=some .outside := by decide +kernel

theorem ftb_limits_protection_to_amounts_in_plan :
    resolve (salesOrIncomeAmnesty "7074") (olderPlan false)=some (.additionalOutsideOrdinaryDeficiency 0 false) ∧
    resolve (salesOrIncomeAmnesty "19777.5") (olderPlan false)=some (.additionalOutsideOrdinaryDeficiency 41750 true) ∧
    resolve (salesOrIncomeAmnesty "19777.5") (olderPlan true)=some (.additionalOutsideOrdinaryDeficiency 0 true) :=
  by decide +kernel

theorem two_amnesty_programs (k : String) (x : Amnesty) (v : AmnestyResult) :
    resolve (salesOrIncomeAmnesty k) x=some v ↔ permits (salesOrIncomeAmnesty k) x v :=
  prescribed_effect (salesOrIncomeAmnesty k) x v
end TaxLaw.ReturnsAndCollectionLaw
