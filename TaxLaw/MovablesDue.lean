import TaxLaw.CollectionAlternate
namespace TaxLaw.UnsecuredBooks
open SourceReading Procedure Merchants Lean
-- §2905 discards fractional cents. Historical changes in the assessment
-- ratio and escape-year rates must already be reflected in the inputs.
def priorRateTax (assessedCents correctRatePPM : Nat) :=
 assessedCents*correctRatePPM/1000000
def lastFollowing (d : Date) := months ⟨d.year,1,31⟩ d.month
def nominal (d : Date) :=
 if d.stamp≤20250731 then California.Date.mk 2025 8 31 else lastFollowing d
theorem orange_due :
 Returns.following (nominal ⟨2025,7,15⟩) [⟨2025,9,1⟩] = some ⟨2025,9,2⟩ := by decide +kernel
def reductionAllowed (caseNum : String) (caused5312 : Bool) :=
 !["501","531.3","531.4","531.5"].contains caseNum && !(caseNum=="531.2" && caused5312)
inductive Route where
 | original
 | withPenaltiesTransferred (previousPenaltyCents : Nat)
 | validReduction (assessedUnder : String) (assesseeCaused : Bool) (deadline4985 : Date)
                   (originalUnpaidCents monthsUntilCorrection : Nat)
 deriving Repr,ToJson,FromJson
structure Current where
 route : Route
 enrolledOn : Date
 assessedCents : Nat
 priorAdjustedRatePPM : Nat
 remit : BillPayment.Remit
 otherDaysOff : List Date
 minuteClosing : Nat
 accruedOriginalTaxMonthsBeforePaymentOrJudgment : Nat
 collectorConvincedNoReceipt : Bool
 collectorAddressFailure : Bool
 actualCostIncurredAndChargedCents : Nat
 datesAndNoAdditionalReliefVerified : Bool
 deriving Repr,ToJson,FromJson
structure Charges where
 originalTaxCents : Nat
 adjustedPaymentThrough : Option Date
 inheritedPenalty : Nat
 tenPercentCents : Nat
 extraCents : Nat
 correctionInterestCents : Nat
 actualCost : Nat
 totalAssessedCents : Nat
 deriving Repr,ToJson,DecidableEq
def newTen (path : Route) (principal : Nat) (applies : Bool) :=
 match path with
 | .withPenaltiesTransferred _ => 0
 | _ => if applies then California.ppm principal 100000 else 0
theorem no_second_penalty (previous amount : Nat) (late : Bool) :
 newTen (.withPenaltiesTransferred previous) amount late = 0 := rfl
def unsecured (x : Current) : Except String Charges := do
 if !x.datesAndNoAdditionalReliefVerified || !x.enrolledOn.valid2025 ||
 !x.otherDaysOff.all (·.valid) || x.minuteClosing≥1440 || x.remit.redemptionUnder3707 then
   throw "核对无担保税单、法定时刻、原计税率及罚款适用月数"
 let principal := priorRateTax x.assessedCents x.priorAdjustedRatePPM
 let mut inherited := 0
 let mut increased := 0
 let mut finalDate := some (nominal x.enrolledOn)
 match x.route with
 | .original => pure ()
 | .withPenaltiesTransferred c =>
   inherited := c
   finalDate := none
 | .validReduction sectionCode fault d unpaid periods =>
   if !reductionAllowed sectionCode fault || !d.valid then throw "本减额途径不可用"
   increased := California.ppm unpaid (periods*10000)
   finalDate := some d
 let mut endDay := none
 let mut late := true
 if let some d := finalDate then
   let some day := Returns.following d x.otherDaysOff | throw "假日需核对"
   let some next := Returns.following (California.Statute.plusDays 1 day) x.otherDaysOff
     | throw "核对收件截止日"
   let r ← BillPayment.creditDate x.remit day next
   let atTime := Secured.Moment.mk day (Secured.closing x.minuteClosing)
   if let .acceptedAt t := r then
     if t.value==atTime.value then throw "到达时间与截止分钟重合，需核实"
   endDay := some day
   late := !Secured.timely atTime r
 let usePenalty := late && !x.collectorConvincedNoReceipt && !x.collectorAddressFailure
 let extra := if usePenalty then California.ppm principal
    (15000*x.accruedOriginalTaxMonthsBeforePaymentOrJudgment) else 0
 let penal := newTen x.route principal usePenalty
 let costs := if late then x.actualCostIncurredAndChargedCents else 0
 return ⟨principal,endDay,inherited,penal,extra,increased,costs,
         principal+inherited+penal+extra+increased+costs⟩
def machines (day : Nat) : Current :=
 let received := California.Date.mk 2025 9 day
 ⟨.original,⟨2025,7,18⟩,12500321,12000,⟨.counter,⟨received,940⟩,none,none,none,
 .complete,false,true,2025⟩,[⟨2025,9,1⟩],1020,0,false,false,0,true⟩
def transferred : Current :=
 {machines 3 with
  route:=.withPenaltiesTransferred 15000,
  accruedOriginalTaxMonthsBeforePaymentOrJudgment:=3}
def due : Article "CA:2901" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (unsecured,lien) := q
    if unsecured then some lien else none)⟩
def complete : Article "CA:2902" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (assessorWritten,asPrescribed) := q
    assessorWritten && asPrescribed)⟩
def mustCollect : Article "CA:2903" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (unsecured,taxDue) := q
    if unsecured then some taxDue else none)⟩
def rates : Article "CA:2905" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (historicalEscape,currAdjusted,priorRate,historicalAssessed,historicalRate) := q
    if historicalEscape then priorRateTax historicalAssessed historicalRate else priorRateTax currAdjusted priorRate)⟩
def transmit : Article "CA:2909.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (onOrAfterDue,practicable,writtenToCollector) := q
    onOrAfterDue && practicable && writtenToCollector)⟩
def cancel : Article "CA:2910.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (convincedNonreceipt,failedAddress) := q
    convincedNonreceipt || failedAddress)⟩
def receipt : Article "CA:2910.5" :=
  ⟨BillPayment.receipt.rule⟩
def onRequest : Article "CA:2910.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (authorized,paidInFull,writtenRequest,deliveryDays) := q
    !(authorized && paidInFull && writtenRequest) || deliveryDays≤30)⟩
def record : Article "CA:2913" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (oppositeEntry,machineRecord,dated) := q
    dated && (oppositeEntry || machineRecord))⟩
def transferAuthority : Article "CA:2921.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (order,legalAdviserConsentsCanceled,transferredAmount) := q
    if order && legalAdviserConsentsCanceled then some (transferredAmount,"transferor or acquiring public entity") else none)⟩
def delinquency : Article "CA:2922" :=
  ⟨onFacts unsecured⟩
def corrected : Article "CA:2922.5" :=
  ⟨direct (fun q : Current => match q.route with | .validReduction .. => true | _ => false) unsecured⟩
end TaxLaw.UnsecuredBooks
