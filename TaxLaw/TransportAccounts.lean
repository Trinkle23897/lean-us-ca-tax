import TaxLaw.FuelEnforcement
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def harborCorrection (transferred calculated : Nat) : Int :=
 if transferred-calculated < 50000 && calculated-transferred < 50000 then 0
 else (calculated:Int)-transferred
theorem exact_threshold_corrected (x : Nat) :
 harborCorrection x (x+50000) = 50000 ∧ harborCorrection (x+50000) x = -50000 := by
 unfold harborCorrection; grind
inductive Program where
 | aircraft | harbor | agriculture | offHighway
 deriving DecidableEq
structure Split where
 toProgram : Nat
 toGeneral : Nat
 toParks : Nat
 deriving DecidableEq
def transferBuckets (p : Program) (day : Date) (ordinary leviedB additional2017 : Nat) : Split :=
 let general := if day.stamp≥20120701 then leviedB else 0
 let parks := if day.stamp≥20171101 && (p == .harbor || p == .offHighway) then additional2017 else 0
 ⟨ordinary+(leviedB-general)+(additional2017-parks),general,parks⟩
theorem transfer_total (p : Program) (d : Date) (a b c : Nat) :
 let r := transferBuckets p d a b c
 r.toProgram+r.toGeneral+r.toParks = a+b+c := by
 dsimp [transferBuckets]
 grind
def withholdOffroad (s : Split) : Option Split :=
 if s.toProgram<833000 then none
 else some ⟨s.toProgram-833000,s.toGeneral+833000,s.toParks⟩
def appliedToHighway (deposits refunds : Nat) :=
 (min deposits refunds,deposits-refunds)
def motorAccount_8351 : Article "CA:8351" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool × Bool × Nat =>
    let (taxInterestPenalty,restitutionAndOtherCourtOrAuthorized,licenseFee,loanGeneral,interferes,currentEarningBP) := q
    (taxInterestPenalty+restitutionAndOtherCourtOrAuthorized+licenseFee,if loanGeneral && !interferes then some currentEarningBP else none))⟩
def appropriation_8352 : Article "CA:8352" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (isChapterPurpose,consistentWithBudget) := q
    isChapterPurpose && consistentWithBudget)⟩
def permitted_8352_1 : Article "CA:8352.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (refundIncludingJudgment,dutiesBoardOrController,overheadProRataClaim) := q
    refundIncludingJudgment || dutiesBoardOrController || overheadProRataClaim)⟩
def transport_8352_2 : Article "CA:8352.2" :=
  ⟨direct (fun chapterAllocation : Bool => chapterAllocation) (fun _ => "Transfer to State Transportation Fund.")⟩
def aeronautics_8352_3 : Article "CA:8352.3" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat × Nat =>
    let (day,regular,special7360bOr7361_1,earlierTwoYearsDue,overhead,actSupport) := q
    let r := transferBuckets .aircraft day regular special7360bOr7361_1 0
    (r.toGeneral+earlierTwoYearsDue,r.toProgram-overhead-actSupport))⟩
def harbors_8352_4 : Article "CA:8352.4" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat × Nat =>
    let (day,regular,b,laterTax,transferred,rateAdjustedCalculation) := q
    (6600000,harborCorrection transferred rateAdjustedCalculation,transferBuckets .harbor day regular b laterTax))⟩
def agriculture_8352_5 : Article "CA:8352.5" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat =>
    let (day,estimatedOrdinaryNet,b,laterTax) := q
    (transferBuckets .agriculture day estimatedOrdinaryNet b laterTax, day.year ≥ 2012 && day.year % 2 == 0, decide (day.month≥10)))⟩
def offroad_8352_6 : Article "CA:8352.6" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat =>
    let (day,ordinary,b,laterTax,startFY) := q
    (withholdOffroad (transferBuckets .offHighway day ordinary b laterTax),startFY≥2013 && (startFY-2013)%5==0))⟩
def conservation_8352_8 : Article "CA:8352.8" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (appropriated,funds,eligibleFederalAgreement,restorationCycle) := q
    appropriated && 100*eligibleFederalAgreement≤40*funds && restorationCycle≤1100000 && eligibleFederalAgreement+restorationCycle≤funds)⟩
def reportCost_8352_9 : Article "CA:8352.9" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (transfer,requiredDeterminedCost) := q
    (transfer-requiredDeterminedCost,requiredDeterminedCost))⟩
def monthly_8353 : Article "CA:8353" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (day,afterOtherPaymentsClosing23) := q
    (afterOtherPaymentsClosing23,({ day with day := 28 } : Date)))⟩
def advance_8359 : Article "CA:8359" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (cashAdvanceNecessary,requestedDollars) := q
    cashAdvanceNecessary && requestedDollars≤5000)⟩
def expenses_8360 : Article "CA:8360" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (appropriation,inStateCourt,chargeUnderPart) := q
    appropriation && inStateCourt && chargeUnderPart)⟩
def transferWithSchedule_9301 : Article "CA:9301" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (received,specifiedReinstatementOverpayment) := q
    received-specifiedReinstatementOverpayment)⟩
def transferWithSchedule_60651 : Article "CA:60651" :=
  ⟨transferWithSchedule_9301.rule⟩
def refundFirst_9302 : Article "CA:9302" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (deposits,refunds) := q
    appliedToHighway deposits refunds)⟩
def refundFirst_9303 : Article "CA:9303" :=
  ⟨refundFirst_9302.rule⟩
def refundFirst_60652 : Article "CA:60652" :=
  ⟨refundFirst_9302.rule⟩
def synchronized_9304 : Article "CA:9304" :=
  ⟨onFacts (fun motorAccountDay : Date => motorAccountDay)⟩
def synchronized_60653 : Article "CA:60653" :=
  ⟨synchronized_9304.rule⟩
def costs_60654 : Article "CA:60654" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (partAdministration,legislativelyAppropriated) := q
    partAdministration && legislativelyAppropriated)⟩
end TaxLaw.FuelSale
