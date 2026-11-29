import TaxLaw.SmallBalances
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
def unpaidCharges (dues paid : List Nat) :=
 if dues.length == paid.length then some ((List.zipWith (·-·) dues paid).sum) else none
def carryCharge (outstanding : Nat) : Int × Int := (-(outstanding:Int),outstanding)
theorem succession_balanced (x : Nat) : (carryCharge x).1+(carryCharge x).2=0 := by
 unfold carryCharge; omega
def neglect (failureDays amount : Nat) := if failureDays≥5 then some amount else none
def extendedRoll : Article "CA:2601" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (authorizedMachineBills,firstMondaySep) := q
    if authorizedMachineBills then (10,16) else (9,firstMondaySep+21))⟩
def collectAll : Article "CA:2602" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (collector,propertyTaxesDue) := q
    if collector then some propertyTaxesDue else none)⟩
def initialCharge : Article "CA:2603" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (localExtended,boardExtended) := q
    localExtended+boardExtended)⟩
def subsequentCharge : Article "CA:2604" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (delivered,taxesAdded,current) := q
    if delivered then current+taxesAdded else current)⟩
def advertisement : Article "CA:2609" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (byNov1,due,delinquency,charges,completeFirst,paymentSitesAndHours) := q
    byNov1 && due && delinquency && charges && completeFirst && paymentSitesAndHours)⟩
def publication : Article "CA:2610" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (countyPaper,weeklyForTwo,minimumSitesPerTownship) := q
    if countyPaper then weeklyForTwo else minimumSitesPerTownship≥3)⟩
def records : Article "CA:2616" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Bool =>
    let (ordinaryMonths,swornSameDay,approved,mechanizedOrdinance,fourWeekReporting) := q
    if mechanizedOrdinance then fourWeekReporting else ordinaryMonths≤12 && swornSameDay && approved)⟩
def beforeFebruary : Article "CA:2623" :=
  ⟨onFacts (fun q : List Nat × Bool =>
    let (penaltiesOnUnmarked,enteredChargedDeliveredBeforeFeb1) := q
    (penaltiesOnUnmarked.sum,enteredChargedDeliveredBeforeFeb1))⟩
def defaultDetails : Article "CA:2624" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (secondDelinquency,preparedCompleteAlphabeticOrNumeric) := q
    !secondDelinquency || preparedCompleteAlphabeticOrNumeric)⟩
def settle : Article "CA:2626" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (reconciledByJune1,collectorIsTreasurer,receipt,immediateAccounting,unpaidTaxesAndPenalties) := q
    if reconciledByJune1 && (collectorIsTreasurer || receipt) && immediateAccounting then some unpaidTaxesAndPenalties else none)⟩
def afterSettlement : Article "CA:2627" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool =>
    let (daysAfter,computeAndEnter,charge,deliveredCertified) := q
    daysAfter≤3 && computeAndEnter && charge && deliveredCertified)⟩
def auditorReport : Article "CA:2628" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (byAug10,secured,delinquentIfPrepared,auditAccess) := q
    byAug10 && secured && delinquentIfPrepared && auditAccess)⟩
def oath : Article "CA:2629" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (auditorAdministered,writtenSubscribed,confirmsCredits) := q
    auditorAdministered && writtenSubscribed && confirmsCredits)⟩
def creditAtFinal : Article "CA:2630" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (charges,payments) := q
    unpaidCharges charges payments)⟩
def handover : Article "CA:2631" :=
  ⟨onFacts carryCharge⟩
def personalExposure : Article "CA:2632" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (days,totalCharged) := q
    neglect days totalCharged)⟩
def officeSuit : Article "CA:2633" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (trigger2632,neglectByDA,demandedByControllerOrBoard) := q
    (trigger2632, trigger2632 && neglectByDA && demandedByControllerOrBoard))⟩
def initialEvidence : Article "CA:2634" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (originalOrCertified,showsUnpaid,rebutted) := q
    originalOrCertified && showsUnpaid && !rebutted)⟩
end TaxLaw.BillPayment
