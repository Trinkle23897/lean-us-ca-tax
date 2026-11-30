import TaxLaw.MarketEntries
import TaxLaw.ExceptionalNotices

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ImmediateGround where
  | termination | political | jeopardy | otherTax | receiver | bankruptEstate | bankruptDebtor
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EarlySale where
  | none | consent | expense | perishable
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DepartureStatus where
  | remaining | citizen | alien
  deriving Repr, DecidableEq, ToJson, FromJson

structure EmergencyAssessment where
  kind : ImmediateGround
  day : California.Date
  periodStart : California.Date
  returnDueExtended : California.Date
  taxAndAdditionsCents : Nat
  precedingYear : Bool := false
  returnPeriodExpired : Bool := false
  returnFiled : Option California.Date := none
  chiefCounselWriting : Bool := false
  immediateCollectionInDanger : Bool := false
  departure : DepartureStatus := .remaining
  regulatoryException : Bool := false
  citizenWaiver : Bool := false
  departureHarmlessFound : Bool := false
  political501c3 : Bool := false
  flagrant : Bool := false
  section4955Cents : Nat := 0
  earlierDeterminations : Nat := 0
  -- 2025 physical possession. Other media valued here meet both statutory tests.
  dollarsCents : Nat := 0
  currencyValue : Nat := 0
  bearerFace : Nat := 0
  designatedMediumValue : Nat := 0
  ownsCash : Bool := false
  identifiedOwnerConfirms : Bool := false
  replacedOnOwner : Bool := false
  priorLawfulAssessment : Bool := false
  debtorTaxResJudicata : Bool := false
  allowedClaimAndReceivershipTerminated : Bool := false
  priorNotice6212 : Bool := false
  decisionAtAssessment : Option Nat := none
  reviewOrFinalAtAssessment : Bool := false
  collected : Nat := 0
  timelyCompliantBond : Nat := 0
  waiverOfStay : Nat := 0
  petitionFiled : Bool := false
  noticeAndPetitionPeriodClosed : Bool := false
  review7429Complete : Bool := false
  action7429 : Bool := false
  taxCourtDetermined : Option Nat := none
  decisionFinal : Bool := false
  reducedBondRequested : Bool := false
  earlySale : EarlySale := .none
  abatedForNoGround : Option California.Date := none
  deriving Repr, ToJson, FromJson
def cashCents6867 (x : EmergencyAssessment) :=
  x.dollarsCents+x.currencyValue+x.bearerFace+x.designatedMediumValue
def presumeCash (x : EmergencyAssessment) :=
  (x.kind == .termination || x.kind == .jeopardy) &&
    Disputes.prima ⟨(cashCents6867 x+99)/100, x.ownsCash, x.identifiedOwnerConfirms⟩
def accelerated (x : EmergencyAssessment) :=
  match x.kind with
  | .termination | .political =>
    x.chiefCounselWriting && (!x.precedingYear || x.day.stamp ≤ x.returnDueExtended.stamp) &&
    (if x.kind == ImmediateGround.political then x.political501c3 && x.flagrant
      else x.immediateCollectionInDanger || presumeCash x)
  | .jeopardy => x.chiefCounselWriting && !x.reviewOrFinalAtAssessment && (x.immediateCollectionInDanger || presumeCash x)
  | .otherTax => x.chiefCounselWriting && x.immediateCollectionInDanger
  | .receiver | .bankruptEstate => !x.priorLawfulAssessment
  | .bankruptDebtor => !x.priorLawfulAssessment && x.debtorTaxResJudicata
def emergencyTax (x : EmergencyAssessment) :=
  if !accelerated x then 0 else
  let cash := if presumeCash x then (37*cashCents6867 x+50)/100 else 0
  let political := if x.kind == .political then x.section4955Cents else 0
  let gross := x.taxAndAdditionsCents+political+cash
  match x.kind with
  | .jeopardy => x.decisionAtAssessment.getD gross
  | .termination | .political => gross - if x.precedingYear then 0 else x.earlierDeterminations
  | _ => gross
structure EmergencyStatus where
  immediate : Bool
  assessedCents : Nat
  presumedCashCents : Nat
  relationBack : Option California.Date
  certificateRequired : Bool
  enforcementDelayed : Bool
  deficiencyMailBy : Option California.Date
  stayedCents : Nat
  saleProtected : Bool
  courtMayReviewEarlySale : Bool
  balanceOnDemand : Nat
  abateExcess : Nat
  refundOrCredit : Nat
  additionalAssessment : Nat
  abatementSuspendsThrough : Option California.Date
  deriving Repr, DecidableEq, ToJson
def emergencyStatus (x : EmergencyAssessment) : EmergencyStatus :=
  let active := accelerated x
  let amount := emergencyTax x
  let terminate := x.kind == .termination || x.kind == .political
  let special := active && (terminate || x.kind == .jeopardy)
  let mail := if !special then none else if terminate then
    some (California.Statute.plusDays 60 (Procedure.later x.returnDueExtended x.returnFiled))
    else if x.priorNotice6212 then none else some (California.Statute.plusDays 60 x.day)
  let abatable := special && x.decisionAtAssessment.isNone && x.taxCourtDetermined.isNone &&
    (x.petitionFiled || !x.noticeAndPetitionPeriodClosed)
  let abated := x.abatedForNoGround.filter (fun _ => abatable)
  let finalAmount := x.taxCourtDetermined.getD amount
  let finalNow := special && x.decisionFinal && x.taxCourtDetermined.isSome
  let saleCase := (special || (active && x.kind == .otherTax)) && abated.isNone
  let pending := special && x.petitionFiled && !finalNow
  let noReturn := x.kind == .termination &&
    x.returnPeriodExpired && !x.returnFiled.any (fun d => d.stamp ≤ x.returnDueExtended.stamp)
  let protect := saleCase && (!x.review7429Complete ||
    (special && !noReturn && (!x.noticeAndPetitionPeriodClosed || pending)))
  let base := min amount x.timelyCompliantBond
  let bond := if special && x.reducedBondRequested && finalAmount < amount
    then base*finalAmount/amount else base
  let stayed := if saleCase && !finalNow &&
    (!special || x.petitionFiled || !x.noticeAndPetitionPeriodClosed)
    then min (amount-x.collected) (bond-x.waiverOfStay) else 0
  let certificate := x.departure == .alien && !x.regulatoryException
  let delay := certificate && x.departureHarmlessFound
  let due := if abated.isSome || (delay && x.kind == .termination) then 0
    else if finalNow then finalAmount-x.collected
    else if x.kind == .receiver then
      (if x.allowedClaimAndReceivershipTerminated then x.taxAndAdditionsCents-x.collected else 0)
    else amount-x.collected-stayed
  let presumed := active && presumeCash x
  ⟨active,amount,if presumed then cashCents6867 x else 0,
    if presumed && x.replacedOnOwner then some x.day else none,
    certificate,delay,mail,stayed,protect && x.earlySale == .none,
    protect && pending && !noReturn && x.earlySale != .none,due,
    if finalNow then amount-finalAmount else if abated.isSome then amount else 0,
    if finalNow then x.collected-finalAmount else 0,
    if finalNow then finalAmount-amount else 0,abated.map (California.Statute.plusDays 10)⟩
def determineEmergency (x : EmergencyAssessment) : Option EmergencyStatus := do
  guard (x.periodStart.valid2025 && x.day.valid && x.returnDueExtended.valid &&
    x.returnFiled.all California.Date.valid &&
    x.abatedForNoGround.all (fun d => d.valid && d.stamp ≥ x.day.stamp))
  return emergencyStatus x
def expedite (kind : ImmediateGround) : EmergencyAssessment :=
  {kind, day := ⟨2025,9,30⟩,periodStart := ⟨2025,1,1⟩,returnDueExtended := ⟨2026,4,15⟩,
   chiefCounselWriting := true, taxAndAdditionsCents := 0, dollarsCents := 1000001, timelyCompliantBond := 100000}
def rescueExempt : EmergencyAssessment :=
  {expedite .political with political501c3 := true, flagrant := true, section4955Cents := 450000}
def receiverClaim : EmergencyAssessment :=
  {expedite .receiver with taxAndAdditionsCents := 200000,allowedClaimAndReceivershipTerminated := true}
theorem cash_above_ten_thousand_only :
    emergencyTax (expedite .jeopardy) = 370000 ∧
    emergencyTax {expedite .jeopardy with dollarsCents := 1000000} = 0 ∧
    emergencyTax {expedite .jeopardy with identifiedOwnerConfirms := true} = 0 :=
  by decide +kernel
theorem bond_reduced_proportionally :
    (emergencyStatus {expedite .jeopardy with
      reducedBondRequested := true, petitionFiled := true, taxCourtDetermined := some 185000}).stayedCents = 50000 :=
  by decide +kernel

def urgentIncomeRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let charge (b : Bool) := pay b v.assessedCents
  let deadline (b : Bool) (d : Option California.Date) := dateIf (b && d.isSome) (d.getD x.day)

  [[charge (on .termination), ok x.immediateCollectionInDanger],
   [dateIf (on .termination && !x.precedingYear) x.day, pay (on .termination) x.earlierDeterminations],
   [pay (on .termination) x.collected],
   [dateIf (x.kind == .termination && x.precedingYear) x.returnDueExtended],
   [deadline (on .termination) v.deficiencyMailBy],
   [traceIf (x.departure == .citizen && x.citizenWaiver) "Apply granted waiver"],
   [checkIf x.regulatoryException "Departure regulations"],
   [traceIf v.certificateRequired "Tax clearance certificate"],
   [traceIf v.enforcementDelayed "Enforcement delayed to ordinary payment time"],
   [deadline (on .termination) v.abatementSuspendsThrough, pay (on .termination) v.balanceOnDemand],
   [checkIf (on .termination) "6331(a)"],
   [checkIf (on .termination) "7429"]]

def urgentPoliticalRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let charge (b : Bool) := pay b v.assessedCents
  let deadline (b : Bool) (d : Option California.Date) := dateIf (b && d.isSome) (d.getD x.day)

  [[ok (on .political)],
   [ok x.political501c3],
   [ok x.flagrant],
   [charge (on .political)],
   [pay (on .political && !x.precedingYear) x.earlierDeterminations],
   [pay (on .political) x.collected],
   [dateIf (x.kind == .political && x.precedingYear) x.returnDueExtended],
   [checkIf x.political501c3 "§4955"],
   [deadline (on .political) v.deficiencyMailBy, deadline (on .political) v.abatementSuspendsThrough]]

def deficiencyJeopardyRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let special := on .termination || on .political || on .jeopardy
  let finalNow := special && x.decisionFinal && x.taxCourtDetermined.isSome
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let charge (b : Bool) := pay b v.assessedCents
  let deadline (b : Bool) (d : Option California.Date) := dateIf (b && d.isSome) (d.getD x.day)

  [[charge (on .jeopardy)],
   [deadline (on .jeopardy) v.deficiencyMailBy],
   [traceIf (on .jeopardy && x.priorNotice6212) "May differ from notice. Notify Tax Court if petition filed."],
   [charge (on .jeopardy && x.decisionAtAssessment.isSome)],
   [traceIf x.reviewOrFinalAtAssessment "Assessment barred"],
   [pay finalNow v.balanceOnDemand, pay finalNow v.abateExcess, pay finalNow v.refundOrCredit, pay finalNow v.additionalAssessment],
   [deadline true v.abatementSuspendsThrough],
   [checkIf (on .jeopardy) "6863"],
   [checkIf (on .jeopardy) "6331(a)"]]

def jeopardyOtherTaxRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let charge (b : Bool) := pay b v.assessedCents

  [[charge (on .otherTax)],
   [checkIf (on .otherTax) "§6331(a)"]]

def jeopardyBondRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let special := on .termination || on .political || on .jeopardy
  let finalNow := special && x.decisionFinal && x.taxCourtDetermined.isSome
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay v.immediate v.stayedCents, pay (x.waiverOfStay > 0) x.waiverOfStay],
   [ok special],
   [traceIf (special && !x.petitionFiled) "Add demand and interest condition on petition deadline"],
   [pay special v.stayedCents, pay finalNow v.balanceOnDemand],
   [ok (special && v.saleProtected)],
   [ok (special && !x.review7429Complete)],
   [ok (special && !x.noticeAndPetitionPeriodClosed)],
   [ok (special && x.petitionFiled && !finalNow)],
   [ok (on .termination && x.returnPeriodExpired && !x.returnFiled.any (fun d => d.stamp ≤ x.returnDueExtended.stamp))],
   [ok (x.earlySale != .none)],
   [ok (x.earlySale == .consent)],
   [ok (x.earlySale == .expense)],
   [ok (x.earlySale == .perishable)],
   [traceIf v.courtMayReviewEarlySale "Tax Court may review by motion"],
   [ok (on .otherTax && v.saleProtected)],
   [ok (on .otherTax && x.action7429 && !x.review7429Complete)],
   [ok (on .otherTax && !x.action7429 && !x.review7429Complete)],
   [ok (on .otherTax && x.earlySale != .none)]]

def unknownCashOwnerRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let deadline (b : Bool) (d : Option California.Date) := dateIf (b && d.isSome) (d.getD x.day)

  List.flatten
    [[[ok (cashCents6867 x > 1000000)],
      [ok x.ownsCash],
      [ok x.identifiedOwnerConfirms],
      [traceIf (presumeCash x) "Single individual income and jeopardy"],
      [pay (presumeCash x) v.presumedCashCents],
      [pay (presumeCash x) v.presumedCashCents],
      [ratioIf (presumeCash x) (v.presumedCashCents*37) 10000],
      [traceIf (presumeCash x && !x.replacedOnOwner) "Possessor is taxpayer for chapters 63, 64 and §7429(a)(1)"],
      [deadline true v.relationBack]],
     List.replicate 3 [pay true (cashCents6867 x)],
     [[pay true x.currencyValue],
      [pay true x.bearerFace]],
     List.replicate 3 [pay (x.designatedMediumValue > 0) x.designatedMediumValue],
     [[pay true (x.currencyValue+x.bearerFace+x.designatedMediumValue)],
      [pay true x.bearerFace],
      [pay true (x.currencyValue+x.designatedMediumValue)]]]

def receiverDeficiencyRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let on (t : ImmediateGround) := v.immediate && x.kind == t
  let insolvent := x.kind == .receiver || x.kind == .bankruptEstate || x.kind == .bankruptDebtor
  let ok (b : Bool) := traceIf b "Applies"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let charge (b : Bool) := pay b v.assessedCents

  [[charge (on .receiver)],
   [charge (on .bankruptDebtor || on .bankruptEstate)],
   [charge (on .bankruptEstate)],
   [charge (on .bankruptDebtor)],
   [ok (!x.priorLawfulAssessment)],
   [traceIf insolvent "Court may hear despite pending Tax Court case"],
   [traceIf insolvent "Court may hear despite pending Tax Court case"],
   [traceIf (x.kind == .receiver) "No new Tax Court petition after receiver appointment"]]

def receiverRemainderRows (x : EmergencyAssessment) : TradeRows :=
  let v := emergencyStatus x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay (x.kind == .receiver && x.allowedClaimAndReceivershipTerminated) v.balanceOnDemand],
   [checkIf (x.kind == .receiver) "6503(b)"],
   [checkIf (x.kind == .receiver) "6161(c)"]]

def urgentProceedingsCalcRule (k : String) (x : EmergencyAssessment) : Option (Resolution EmergencyStatus) := do
  guard (["US:6851","US:6852","US:6861","US:6862","US:6863","US:6867","US:6871","US:6873"].contains k)
  let r ← determineEmergency x
  return .onlyWhen true r r

theorem urgentProceedingsCalc_exact (k : String) (x : EmergencyAssessment) (r : EmergencyStatus) :
    resolve (urgentProceedingsCalcRule k) x = some r ↔ permits (urgentProceedingsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive UrgentProceedingsQuestion where
  | urgentIncome (facts : EmergencyAssessment)
  | urgentPolitical (facts : EmergencyAssessment)
  | deficiencyJeopardy (facts : EmergencyAssessment)
  | jeopardyOtherTax (facts : EmergencyAssessment)
  | jeopardyBond (facts : EmergencyAssessment)
  | unknownCashOwner (facts : EmergencyAssessment)
  | receiverDeficiency (facts : EmergencyAssessment)
  | receiverRemainder (facts : EmergencyAssessment)
  deriving Repr, ToJson, FromJson

def urgentProceedingsPlan : UrgentProceedingsQuestion → Plan TradeEffect
  | .urgentIncome x => ⟨"US:6851",urgentIncomeRows x⟩
  | .urgentPolitical x => ⟨"US:6852",urgentPoliticalRows x⟩
  | .deficiencyJeopardy x => ⟨"US:6861",deficiencyJeopardyRows x⟩
  | .jeopardyOtherTax x => ⟨"US:6862",jeopardyOtherTaxRows x⟩
  | .jeopardyBond x => ⟨"US:6863",jeopardyBondRows x⟩
  | .unknownCashOwner x => ⟨"US:6867",unknownCashOwnerRows x⟩
  | .receiverDeficiency x => ⟨"US:6871",receiverDeficiencyRows x⟩
  | .receiverRemainder x => ⟨"US:6873",receiverRemainderRows x⟩

abbrev urgentProceedingsRule := readPlan urgentProceedingsPlan
theorem urgentProceedings_cases (k : String) (x : UrgentProceedingsQuestion) (v : Judgments TradeEffect) :
    resolve (urgentProceedingsRule k) x = some v ↔ permits (urgentProceedingsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
