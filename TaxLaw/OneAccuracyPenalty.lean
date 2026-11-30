import TaxLaw.ReadingEveryParagraph
import TaxLaw.ValuationPenaltyTests
import TaxLaw.FraudAndCollection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure RelatedRules where
  returnFiled : Date
  proposedAssessment : Date
  amnestyLastDay : Date
  auditProtestAppealSettlementOrCaseAtOpening : Bool
  includedInCombinedReport25101or25110 : Bool
  amountRequiredInCombinedReportCents : Nat
  deriving Repr,ToJson,FromJson

structure AccuracyPortion where
  income : IncomeComparison
  shortfall : Underpayment
  -- Use disjoint portions. Every supplied ground must pertain to this portion.
  underpaidHereCents : Nat
  ordinaryIncomeItem : Bool
  lackOfReasonableAttempt : Bool
  carelessRecklessOrIntentionalDisregard : Bool
  value : Misvaluation
  cause : CauseEvidence
  disclosedEconomicFactsWithReturn : Bool
  economicDisclosureCorrection : Option Nat
  contacted : Option Nat
  regulatoryCutoff : Option Nat
  omittedAssetReports : List String
  inconsistency1014f : Bool
  overstated170p : Bool
  fraudPenalty : Bool
  reportablePenalty : Bool
  imposed19774 : Bool
  state : RelatedRules
  deriving Repr,ToJson,FromJson

def available19164 (x : AccuracyPortion) :=
  x.state.proposedAssessment.valid && x.state.returnFiled.valid &&
    (x.income.threshold.filer == .individual || x.income.threshold.starts.year≥1990 ||
      x.state.proposedAssessment.stamp>19910716)

def historicalDoubling (x : AccuracyPortion) :=
  x.income.threshold.starts.year<2003 && !x.reportablePenalty &&
  x.state.proposedAssessment.stamp>x.state.amnestyLastDay.stamp &&
    !x.state.auditProtestAppealSettlementOrCaseAtOpening

def neglect6662 (x : AccuracyPortion) := x.lackOfReasonableAttempt || x.carelessRecklessOrIntentionalDisregard
def undisclosedAsset (x : AccuracyPortion) :=
  x.omittedAssetReports.any (fun s => ["6038","6038B","6038D","6046A","6048"].contains s)
def lateEconomic (x : AccuracyPortion) :=
  x.cause.noneconomic6662b6 && !(x.disclosedEconomicFactsWithReturn ||
    x.economicDisclosureCorrection.any fun d => timelyChange d x.contacted x.regulatoryCutoff)
def suspectValue (ca gross : Bool) (x : AccuracyPortion) :=
   (!ca || x.state.returnFiled.year≥2010) && valueViolation ca gross x.income.threshold.filer x.value
def easement (ca : Bool) (x : AccuracyPortion) :=
   x.cause.easement6662b10 && (!ca || x.state.returnFiled.year≥2024)
def grossInaccuracy (ca : Bool) (x : AccuracyPortion) := suspectValue ca true x || easement ca x

def separateIncomeBase (ca : Bool) (x : AccuracyPortion) :=
  if x.ordinaryIncomeItem then ordinaryChargeBase ca x.income else 0
def extraAccuracyGround (ca : Bool) (x : AccuracyPortion) :=
  neglect6662 x || suspectValue ca false x || easement ca x || (!ca && x.cause.noneconomic6662b6) ||
    undisclosedAsset x || x.inconsistency1014f || x.overstated170p

-- 6662(e)(3)(D) is a separate limit on reasonable cause. For a
-- charity asset derive the valuation grade from the amounts if available.
def causeAgainstAccuracy (ca : Bool) (x : AccuracyPortion) :=
  let v := x.value
  let donation := x.cause.donation
  let grade := if propertyTest true v then DonationValuation.gross
     else if propertyTest false v then .substantial else donation.level
  let e := {x.cause with noneconomic6662b6:= !ca && x.cause.noneconomic6662b6,
                          easement6662b10:=easement ca x,donation:={donation with level:=grade}}
  ordinaryCause e && v.applicable482Portion.all except482

def reservedForOther (ca : Bool) (x : AccuracyPortion) :=
   x.fraudPenalty || (ca && x.imposed19774) ||
   (x.reportablePenalty && !(grossInaccuracy ca x || (!ca && lateEconomic x)))

def accuracyBase (ca : Bool) (x : AccuracyPortion) :=
   if x.income.threshold.starts.valid && x.shortfall.taxpayerFiledOtherThan6020b &&
          (!ca || available19164 x) && !reservedForOther ca x && !causeAgainstAccuracy ca x then
       let paidShort := min (underpaid x.shortfall) x.underpaidHereCents
       if extraAccuracyGround ca x then paidShort else min paidShort (separateIncomeBase ca x)
   else 0

-- No stacking within one portion. Use the highest triggered percentage.
def accuracyPercent (ca : Bool) (x : AccuracyPortion) :=
   if x.overstated170p then 50
   else if grossInaccuracy ca x || undisclosedAsset x || (!ca && lateEconomic x) ||
       (ca && historicalDoubling x) then 40 else 20
def accuracyNumerator (ca : Bool) (x : AccuracyPortion) :=
   accuracyBase ca x * accuracyPercent ca x

theorem fraud_bars_accuracy (ca : Bool) (x : AccuracyPortion) (h : x.fraudPenalty) :
   accuracyNumerator ca x=0 := by simp [accuracyNumerator,accuracyBase,reservedForOther,h]

theorem one_penalty_rate (ca : Bool) (x : AccuracyPortion) :
   accuracyPercent ca x=20 ∨ accuracyPercent ca x=40 ∨ accuracyPercent ca x=50 := by
  unfold accuracyPercent
  split <;> (try split) <;> omega

def modernCounsel : RelatedRules :=
   ⟨⟨2026,4,15⟩,⟨2026,10,15⟩,⟨2005,3,31⟩,false,false,0⟩
def inaccurateCorp (gap : Nat) : AccuracyPortion :=
   ⟨corpShortfall gap,⟨true,⟨2000000,[],0⟩,⟨2000000-gap,[],0⟩,0,[]⟩,gap,true,false,false,
      valuationExample 100 0,weakCause,false,none,none,none,[],false,false,
      false,false,false,modernCounsel⟩

def grossAndCareless : AccuracyPortion :=
  { inaccurateCorp 1500000 with
     carelessRecklessOrIntentionalDisregard:=true,
     value:=valuationExample 200 1500000 }

theorem no_triple_charge :
   accuracyNumerator false grossAndCareless=100*600000 ∧
   accuracyNumerator true (inaccurateCorp 250100)=100*50020 ∧
   accuracyNumerator false (inaccurateCorp 250100)=0 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
