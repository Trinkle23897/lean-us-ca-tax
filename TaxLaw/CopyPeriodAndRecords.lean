import TaxLaw.RegulatingMachineReadableFiling
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData (MissingReturn Parts)
deriving instance Repr, ToJson, FromJson for MissingReturn, Parts
deriving instance DecidableEq for Parts

-- Sum components before applying the selected final-amount rule.
-- For a negative total display the rounded magnitude with its sign.
def signedDisplay (rule : Parts) (cents : List Int) : Int :=
  let x := cents.sum
  let mag := Int.ofNat (ReturnsData.shown rule [x.natAbs])
  if x<0 then -mag else mag

def roundingPlan (k : String) (selected : Parts) (useExactUnderRegulations : Bool)
   (cents : List Int) : Plan MediaEffect :=
  let used := if useExactUnderRegulations then Parts.asIs else selected
  let needs := cents.sum % 100  !=  0
  ⟨k,[
    [media needs false "Authority may prescribe whole-dollar treatment for displayed form amounts."],
    [media (needs && used == .dropCents) false "Disregard the fractional part."],
    [media (needs && used == .nearestDollar) false "Increment the whole-dollar amount for a fraction of at least one half."],
    [media useExactUnderRegulations false "Person elects permitted reporting without whole-dollar convention."],
    [clause True False (.monetaryCents (signedDisplay used cents)),
     media true false "Apply convention only to final amount, preserving intermediate figures."]]⟩

theorem components_not_rounded (h : Parts) (items : List Int) :
    signedDisplay h items = signedDisplay h [items.sum] := by simp [signedDisplay]

theorem hundredths_matter :
    signedDisplay .nearestDollar [149,149]=300 ∧
    signedDisplay .nearestDollar [149]+signedDisplay .nearestDollar [149]=200 ∧
    signedDisplay .nearestDollar [25,-75]= -100 := by decide +kernel

structure CopyRetention where
  preparerForCoveredReturnOrClaim : Bool
  datePrepared : Date
  presentedForSignature : Date
  inspectionRequested : Bool
  multiplePreparersSameReturn : Bool
  anotherSatisfiedCopyRuleUnderRegulations : Bool
  anotherSatisfiedRetentionRuleUnderRegulations : Bool
  deriving Repr, ToJson, FromJson

def termsForCopy (x : CopyRetention) : List (List (Norm MediaEffect)) :=
   let covered := x.preparerForCoveredReturnOrClaim
   let delegated := x.multiplePreparersSameReturn && x.anotherSatisfiedRetentionRuleUnderRegulations
   let provided := x.multiplePreparersSameReturn && x.anotherSatisfiedCopyRuleUnderRegulations
   let through := if x.datePrepared.valid then some (ReturnsData.retainEnd x.datePrepared) else none
   let presented := if x.presentedForSignature.valid then some x.presentedForSignature else none
   [[clause covered provided (.deadline "Deliver completed copy by presentation for signature" presented)],
    [clause covered delegated (.deadline "Retain through" through)],
    [media covered delegated "Keep a completed copy or a list with taxpayer name and identification number."],
    [media (covered && x.inspectionRequested) delegated "Make list or copy available for inspection on request."],
    [media x.multiplePreparersSameReturn false
      "Secretary prescribes rules crediting one preparer's compliance to others separately under (a) and (b)."],
    [media true false "Use §6696(e) return and claim definitions and §6060(c) return period."]]

def personalCopy : CopyRetention :=
    ⟨true,⟨2026,7,1⟩,⟨2026,7,7⟩,true,true,true,false⟩

inductive TaxDocuments where
 | requiredRecords (taxLiabilityOrCollection specificNoticeOrRule chargedTipEmployer : Bool)
 | officerPrepares (facts : MissingReturn) (subscribedBySecretary : Bool)
 | requestedPeriod (required alreadySet : Bool)
 | registrationOfPreparers (workDay : Date) (employerForOtherOrSelfEmployedPreparer
       necessaryInfoOtherwiseAvailable alternativeAuthorized : Bool) (office : OfficeCalendar)
 | preparerRetains (retention : CopyRetention)
 | stateRetains (retention : CopyRetention)
 | federalFractions (rule : Parts) (electExact : Bool) (amountsCents : List Int)
 | stateFractions (rule : Parts) (electExact : Bool) (amountsCents : List Int)
 | recordedAssessment (taxpayerRequestedCopy : Bool)
 deriving Repr, ToJson, FromJson

def statements : TaxDocuments → Plan MediaEffect
 | .requiredRecords liable otherwise tips => ⟨"US:6001",[[
    media liable false "Keep prescribed records, provide statements and returns and comply with rules.",
    media otherwise false "Secretary may require records, statements or returns necessary to determine liability.",
    media tips false "Charged-tip record duty limited to charge receipts, necessary §6053(c) records and employee §6053(a) statements."]]⟩
 | .officerPrepares x subscribed =>
   let (may,accept,must) := ReturnsData.substitution x
   ⟨"US:6020",[
    [media may false "Secretary may prepare with consent to disclose necessary information.",
     media accept false "May receive the return signed by the taxpayer as that taxpayer's return."],
    [media must false "Secretary must make return from own knowledge, testimony or other information despite nonwillfulness."],
    [media (must && subscribed) false "Subscribed substitute prima facie sufficient for all legal purposes."]]⟩
 | .requestedPeriod required fixed => sentence "US:6101"
    (media required fixed "Secretary may set period or as-of date by regulation.")
 | .registrationOfPreparers d employed elsewhere authorized c =>
   let substituteAllowed := elsewhere && authorized
   let last := ReturnsData.preparerPeriodEnd d
   ⟨"US:6060",[
    [media employed substituteAllowed "Report name, taxpayer number and workplace of every preparer employed in period in prescribed manner.",
     clause (employed ∧ d.valid) substituteAllowed (.deadline "First July 31 after return period" (realLastDay c ⟨last.year,7,31⟩ none))],
    [media elsewhere false "Secretary may approve alternative reporting."],
    [clause d.valid False (.deadline "Close of twelve-month period beginning July 1" (some last))]]⟩
 | .preparerRetains x => ⟨"US:6107",termsForCopy x⟩
 | .stateRetains x => ⟨"18625",[(termsForCopy x).flatten]⟩
 | .federalFractions rule preserve xs => roundingPlan "US:6102" rule preserve xs
 | .stateFractions rule preserve xs => roundingPlan "18623" rule preserve xs
 | .recordedAssessment asked => ⟨"US:6203", [ [
     media true false "Assess by recording liability in the Secretary's office in the prescribed manner.",
     media asked false "Provide the taxpayer a copy of that record."]]⟩

theorem state_copies_incorporate (q : CopyRetention) :
   decidePlan (statements (.stateRetains q)) = [(decidePlan (statements (.preparerRetains q))).flatten] := rfl

theorem rounding_incorporates (rule : Parts) (precise : Bool) (xs : List Int) :
    decidePlan (statements (.federalFractions rule precise xs)) =
     decidePlan (statements (.stateFractions rule precise xs)) := rfl

theorem retention_ignores_delivery :
    let p := decidePlan (statements (.preparerRetains personalCopy))
    claimAt p 0 0 = some .excepted ∧
    claimAt p 1 0 = some (.enacted (.deadline "Retain through" (some ⟨2030,6,30⟩))) := by decide +kernel

abbrev TaxDocumentsOutcome := Judgments MediaEffect
abbrev returnDocumentsRule := readPlan statements

theorem returnDocuments_cases (k : String) (x : TaxDocuments) (v : TaxDocumentsOutcome) :
    resolve (returnDocumentsRule k) x=some v ↔ permits (returnDocumentsRule k) x v :=
  prescribed_effect (returnDocumentsRule k) x v
end TaxLaw.CodeConstructionLaw
