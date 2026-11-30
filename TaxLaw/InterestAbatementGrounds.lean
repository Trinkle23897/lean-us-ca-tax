import TaxLaw.ContestedDeficiency
import TaxLaw.FranchiseErroneousPayment
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- FTB 3701 follows Treas. Reg. §301.6404-2(b) when classifying acts.
inductive AdministrativeAct where
  | mechanical (prerequisitesComplete usesJudgment : Bool)
  | caseRecordsLost | personnelManagement | generalPolicy | legalJudgment | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure FederalAbatement where
  basedOnRelatedFinalFederalDetermination : Bool
  issuedOn : Date
  irsAbated6404e : Bool
  first : Date
  through : Date
  ftbAssessmentYearOpen : Bool
  ftbRefundYearOpen : Bool
  deriving Repr, ToJson, FromJson
inductive InterestGround where
  | deficiency (proposed officialFTBAction unreasonableErrorOrDelay : Bool)
  | delayedPayment19033 (officialFTBAction dilatory : Bool)
  | federal (facts : FederalAbatement)
  | other
  deriving Repr, ToJson, FromJson
-- Work day by day for each paid or unpaid portion to intersect the IRS
-- abatement period exactly and handle a deficiency becoming final mid-period.
structure AbatementSlice where
  taxableYearBegins : Date
  accrued : Date
  accruedCents : Nat
  attributableCents : Nat
  act : AdministrativeAct
  actInThisCase : Bool
  errorOrDelayOn : Date
  firstWrittenContactOnThisMatter : Option Date
  sameDayContactPrecededError : Bool
  significantTaxpayerContribution : Bool
  ground : InterestGround
  deriving Repr, ToJson, FromJson
def qualifyingAgencyAct (i : AbatementSlice) :=
  let d := i.taxableYearBegins
  let ministerial := i.act == .mechanical true false
  let managerial := i.act == .caseRecordsLost || i.act == .personnelManagement
  i.actInThisCase && d.valid && i.accrued.valid && i.errorOrDelayOn.valid &&
    i.accrued.stamp > 19870925 && (ministerial || (managerial && d.year ≥ 1998))
def stateErrorConsidered (i : AbatementSlice) :=
  !i.significantTaxpayerContribution && i.errorOrDelayOn.stamp ≤ i.accrued.stamp &&
  i.firstWrittenContactOnThisMatter.any (fun d =>
    d.valid && (d.stamp < i.errorOrDelayOn.stamp || (d == i.errorOrDelayOn && i.sameDayContactPrecededError)))
def sameIRSPeriod (i : AbatementSlice) (f : FederalAbatement) :=
  f.basedOnRelatedFinalFederalDetermination && f.issuedOn.valid && f.irsAbated6404e &&
    i.errorOrDelayOn.stamp ≤ f.issuedOn.stamp &&
    f.first.valid && f.through.valid && f.first.stamp ≤ i.accrued.stamp && i.accrued.stamp ≤ f.through.stamp &&
    (f.ftbAssessmentYearOpen || f.ftbRefundYearOpen)
def allowedGround (i : AbatementSlice) : Nat :=
  if !qualifyingAgencyAct i then 0
  else match i.ground with
  | .deficiency _ true true => if stateErrorConsidered i then 1 else 0
  | .delayedPayment19033 true true => if stateErrorConsidered i then 2 else 0
  | .federal f => if sameIRSPeriod i f then 3 else 0
  | _ => 0
def abatementCeiling (i : AbatementSlice) : Nat :=
  let ground := allowedGround i
  if ground == 0 then 0
  else if ground == 3 then i.accruedCents
  else min i.accruedCents i.attributableCents
theorem abatement_cannot_exceed_accrual (i : AbatementSlice) : abatementCeiling i ≤ i.accruedCents := by
  simp only [abatementCeiling]
  split <;> first | omega | split <;> omega
def relatedIRSAbatement : FederalAbatement :=
  ⟨true,⟨2024,6,3⟩,true,⟨2024,5,3⟩,⟨2024,6,3⟩,false,true⟩
def federalInterestDay : AbatementSlice :=
  ⟨⟨2021,1,1⟩,⟨2024,6,3⟩,195,12,.caseRecordsLost,true,⟨2024,5,1⟩,none,false,false,.federal relatedIRSAbatement⟩
def stateInterestDay : AbatementSlice :=
  {federalInterestDay with
     firstWrittenContactOnThisMatter := some ⟨2024,4,30⟩,ground := .deficiency false true true}
theorem related_federal_period_is_intersected :
    abatementCeiling federalInterestDay = 195 ∧
    abatementCeiling {federalInterestDay with accrued := ⟨2024,6,4⟩} = 0 ∧
    abatementCeiling {federalInterestDay with errorOrDelayOn := ⟨2024,6,4⟩} = 0 ∧
    abatementCeiling stateInterestDay = 12 ∧
    abatementCeiling {stateInterestDay with significantTaxpayerContribution := true} = 0 ∧
    abatementCeiling {stateInterestDay with taxableYearBegins := ⟨1997,12,31⟩} = 0 ∧
    abatementCeiling {stateInterestDay with act := .legalJudgment} = 0 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
