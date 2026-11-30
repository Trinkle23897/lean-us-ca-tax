import TaxLaw.BenefitNotice
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open EmployeePlan (Defaults DailyCost Violation)

def soonerDate (a b : Date) := if a.stamp≤b.stamp then a else b
def laterDate (a b : Date) := if a.stamp≤b.stamp then b else a

structure BenefitBreach where
  beneficiariesOfOneFailure : Nat
  firstFailure : Date
  actualOrDiligentKnowledge : Option Date := none
  restoredFullyOn : Option Date := none
  examNoticeForRelevantPeriod : Option Date := none
  reasonableWithoutWillfulNeglect : Bool
  diligenceAcceptedBeforeKnowledge : Bool
  diligentIssuingNotice : Bool := false
  moreThanDeMinimis : Bool := false
  applicablePriorCombinedOutlay : Nat
  priorAssessmentsOnSameCeilingCents : Nat := 0
  waiverGrantedCents : Nat := 0
  deriving Repr, ToJson, FromJson

inductive PlanPayor where
  | employer | plan | designatedThirdPerson
  deriving DecidableEq, Repr, ToJson, FromJson

structure BreachBill where
  payor : PlanPayor
  begins : Date
  ends : Date
  effectiveDays : Nat
  daysOfDiligentIgnorance : Nat
  timelyRelief : Bool
  dailyCost : DailyCost
  unspentCeilingCents : Option Nat
  beforeWaiverCents : Nat
  dueCents : Nat
  deriving Repr, DecidableEq, ToJson

/-- One event and one liable party. Failure days and annual limits belong
    to calendar 2025. Retroactive corrections may occur in a later year. -/
def benefitBill (x : BenefitBreach) (k : Violation) (subject : Bool) (payor : PlanPayor)
    (notBefore stop : Option Date) (churchD : Bool) (churchLastDay : Option Date) : Option BreachBill := do
  guard (x.firstFailure.valid &&
    [x.actualOrDiligentKnowledge,x.restoredFullyOn,x.examNoticeForRelevantPeriod,notBefore,stop,churchLastDay].all
      (Option.all Date.valid) && x.restoredFullyOn.all (fun d => d.stamp≥x.firstFailure.stamp))
  let first := laterDate (laterDate x.firstFailure ⟨2025,1,1⟩) (notBefore.getD x.firstFailure)
  let yearEnd := Date.mk 2025 12 31
  let final := soonerDate (soonerDate yearEnd (stop.getD yearEnd)) (x.restoredFullyOn.getD yearEnd)
  let days := if subject then Home.ordinal final+1-Home.ordinal first else 0
  let known := x.actualOrDiligentKnowledge
  let ignorance := if x.diligenceAcceptedBeforeKnowledge then
    min days ((known.map (fun d => Home.ordinal d-Home.ordinal first)).getD days) else 0
  let endCure := if churchD then churchLastDay else known.map (Statute.plusDays 29)
  let cured := x.restoredFullyOn.any (fun d => endCure.any (fun e => d.stamp≤e.stamp))
  let audit := !churchD && x.examNoticeForRelevantPeriod.any
    (fun d => x.restoredFullyOn.all (fun c => c.stamp≥d.stamp))
  let third := payor==.designatedThirdPerson
  let original : Defaults :=
    ⟨k,x.beneficiariesOfOneFailure,days,ignorance,x.reasonableWithoutWillfulNeglect,
      x.diligentIssuingNotice,cured,audit,x.moreThanDeMinimis && !third,x.applicablePriorCombinedOutlay,0,true⟩
  let cost := EmployeePlan.daily original
  let cap := if third && EmployeePlan.excused original then some 200000000 else cost.annualLimit?
  let limit := cap.map (fun n => n-x.priorAssessmentsOnSameCeilingCents)
  let gross := max cost.preliminaryCents cost.examinationFloorCents
  let capped := if cost.planExempt then 0 else min gross (limit.getD gross)
  guard (x.waiverGrantedCents≤capped && (x.waiverGrantedCents==0 || x.reasonableWithoutWillfulNeglect))
  return ⟨payor,first,final,days,ignorance,EmployeePlan.excused original && cured,cost,limit,capped,
    capped-x.waiverGrantedCents⟩

structure ChapterHealth where
  failure : BenefitBreach
  chapter100RequirementInEffect : Bool
  multiEmployer : Bool
  mewa : Bool := false
  failureOfRenewability9803 : Bool := false
  church : Bool := false
  endOfChurchCorrectionPeriod : Option Date := none
  estimatedForNewEmployer : Bool := false
  predecessorIncluded : Bool := false
  priorAverageStaff : Nat
  openingStaff : Nat
  healthInsuranceOnly : Bool
  solelyIssuerFailure : Bool
  maternityRule9811 : Bool
  pharmacyContract9826Only : Bool := false
  deriving Repr, ToJson, FromJson

def chapterHealthBill (x : ChapterHealth) : Option BreachBill :=
  let k := Violation.chapter100 x.priorAverageStaff x.openingStaff
    x.healthInsuranceOnly x.solelyIssuerFailure x.maternityRule9811
  let payor := if x.multiEmployer || (x.mewa && x.failureOfRenewability9803) then PlanPayor.plan else .employer
  benefitBill x.failure k (x.chapter100RequirementInEffect && !x.pharmacyContract9826Only) payor
    none none x.church x.endOfChurchCorrectionPeriod

structure ReductionNotice where
  failure : BenefitBreach
  definedBenefit401 : Bool
  individualAccountFunding412 : Bool
  governmentOrUnelectedChurch : Bool
  multiEmployer : Bool
  significantReductionAfterEarlyRetirementTest : Bool
  reducesEarlyRetirement : Bool
  accruedParticipants : Nat
  alternatePayeesAffected : Nat
  choicePlan : Bool := false
  secretaryExempted : Bool := false
  specialRegulatoryNoticeDays : Option Nat := none
  effective : Date
  furnished : Option Date := none
  adequateToAllIncludingUnionContributors : Bool := false
  noticePreAdoption : Bool := false
  laterMaterialChange : Bool := false
  designatedInWriting : Bool := false
  approvedElectronic : Bool := false
  deriving Repr, ToJson, FromJson

def ReductionNotice.mandatory (x : ReductionNotice) :=
  !x.governmentOrUnelectedChurch && (x.definedBenefit401 || x.individualAccountFunding412) &&
    x.significantReductionAfterEarlyRetirementTest && !x.secretaryExempted

def ReductionNotice.lead (x : ReductionNotice) :=
  x.specialRegulatoryNoticeDays.getD (if x.accruedParticipants<100 || x.multiEmployer then 15 else 45)

def reductionBill (x : ReductionNotice) : Option BreachBill := do
  guard (x.effective.valid && x.furnished.all Date.valid &&
    x.alternatePayeesAffected≤x.failure.beneficiariesOfOneFailure)
  let adequate := x.adequateToAllIncludingUnionContributors && !(x.noticePreAdoption && x.laterMaterialChange)
  let delivers := if adequate then x.furnished else none
  let timely := delivers.any (fun d => (Statute.plusDays x.lead d).stamp≤x.effective.stamp)
  let corrected := delivers.map (fun d => soonerDate d (x.failure.restoredFullyOn.getD d))
  let breach := if timely || corrected.isNone then x.failure else {x.failure with restoredFullyOn := corrected}
  benefitBill breach .pensionNotice (x.mandatory && !timely)
    (if x.multiEmployer then .plan else .employer) none none false none

def missedBenefit : BenefitBreach := {
  beneficiariesOfOneFailure := 3,firstFailure := ⟨2025,2,1⟩,actualOrDiligentKnowledge := some ⟨2025,3,1⟩,
  restoredFullyOn := some ⟨2025,3,30⟩,examNoticeForRelevantPeriod := some ⟨2025,3,29⟩,
  reasonableWithoutWillfulNeglect := true,diligenceAcceptedBeforeKnowledge := true,
  applicablePriorCombinedOutlay := 700000}

def issuerFailure (maternity : Bool) : ChapterHealth := {
  failure := missedBenefit,chapter100RequirementInEffect := true,multiEmployer := false,
  priorAverageStaff := 20,openingStaff := 15,healthInsuranceOnly := true,
  solelyIssuerFailure := true,maternityRule9811 := maternity}

def reducedPension : ReductionNotice := {
  failure := {missedBenefit with diligentIssuingNotice := true,restoredFullyOn := none},
  definedBenefit401 := true,individualAccountFunding412 := false,governmentOrUnelectedChurch := false,
  multiEmployer := false,significantReductionAfterEarlyRetirementTest := true,reducesEarlyRetirement := true,
  accruedParticipants := 120,alternatePayeesAffected := 1,effective := ⟨2025,3,17⟩,
  furnished := some ⟨2025,3,31⟩,adequateToAllIncludingUnionContributors := true}

theorem maternity_issuer_failure_has_exam_floor :
    (chapterHealthBill (issuerFailure false)).map (·.dueCents) = some 0 ∧
    (chapterHealthBill (issuerFailure true)).map (·.dueCents) = some 750000 := by decide +kernel

theorem pension_cure_on_day_thirty_one :
    (reductionBill reducedPension).map (·.dueCents) = some 930000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
