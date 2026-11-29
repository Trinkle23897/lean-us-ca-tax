import TaxLaw.OmittedStatements
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Promoted where
  organizingOrSalesActivity : Bool
  knownOrReasonToKnowMaterialFalseBenefitClaim : Bool
  grossFees : Nat
  materialAndDirectDeductionOrCreditLink : Bool
  stated : Nat
  real : Nat
  lowerIncomeEstablished : Bool
  grantedValuationWaiverForBasisAndFaith : Nat
def promotion (x : Promoted) :=
  if !x.organizingOrSalesActivity then 0 else
  if x.knownOrReasonToKnowMaterialFalseBenefitClaim then 50*x.grossFees
  else if x.materialAndDirectDeductionOrCreditLink && x.stated > 2*x.real then
    100*((if x.lowerIncomeEstablished then min x.grossFees 1000 else 1000) -
            x.grantedValuationWaiverForBasisAndFaith)
  else 0
def spread : Article "US:6700" := ⟨onFacts promotion⟩
def spreadCA : Article "CA:19177" := ⟨onFacts promotion⟩
structure Aided where
  advisedPreparedOrProcured : Bool
  onlyMechanical : Bool
  useInMaterialMatterForeseeable : Bool
  knownWouldUnderstateOthersTax : Bool
  samePersonTaxpayerPeriodOrEventAlreadyChargedOtherDocument : Bool
  documentRelatesToCorporation : Bool
  deriving Repr,ToJson,FromJson
def forDocument (q : Aided) :=
  if q.advisedPreparedOrProcured && !q.onlyMechanical && q.useInMaterialMatterForeseeable &&
      q.knownWouldUnderstateOthersTax && !q.samePersonTaxpayerPeriodOrEventAlreadyChargedOtherDocument
  then if q.documentRelatesToCorporation then 10000 else 1000 else 0
def aided : Article "US:6701" := ⟨onFacts forDocument⟩
def aiding : Article "CA:19178" := ⟨onFacts forDocument⟩
def incidental (charged6701 : Bool) (p : Position) (y : Promoted) :=
   if charged6701 then (0,0,0) else
     let a := atRates false false p
     (promotion y,a.initialOrdinaryCents,a.additionalRecklessCentsAfterPaidOrdinary)
theorem bars_preparer (p : Position) (y : Promoted) : incidental true p y = (0,0,0) := rfl
structure Submission where
  returnPurported : Bool
  cannotJudgeOrFaciallyWrong : Bool
  coveredSubmission : Bool
  listedFrivolousOrImpedes : Bool
  daysAfterNoticeUntilWithdrawal : Option Nat
  lawfulReductionActuallyGranted : Nat
def frivolousFee (s : Submission) :=
  if s.listedFrivolousOrImpedes &&
    (if s.returnPurported then s.cannotJudgeOrFaciallyWrong else
      s.coveredSubmission && !s.daysAfterNoticeUntilWithdrawal.any (· ≤ 30))
  then 5000 - s.lawfulReductionActuallyGranted else 0
def returnsFrivolous : Article "US:6702" := ⟨onFacts frivolousFee⟩
def submissionsCA : Article "CA:19179" := ⟨onFacts frivolousFee⟩
theorem withdraw_submission (s : Submission) (r : !s.returnPurported)
    (inTime : s.daysAfterNoticeUntilWithdrawal.any (· ≤ 30)) : frivolousFee s = 0 := by
  simp at r; simp [frivolousFee,r,inTime]
def courtCost : Article "US:6673" :=
  ⟨onFacts (fun p : Bool × Bool × Bool × Bool =>
    let (taxCourt,action7433,frivolousOrGroundless,primarilyDelayOrUnreasonableFailureToExhaust) := p
    if taxCourt && (frivolousOrGroundless || primarilyDelayOrUnreasonableFailureToExhaust) then 25000
    else if action7433 && frivolousOrGroundless then 10000 else 0)⟩
end TaxLaw.Preparers
