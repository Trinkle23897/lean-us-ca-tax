import TaxLaw.MarketEntries
import TaxLaw.TelephoneFunds
import TaxLaw.ElectionContinuityForS
import TaxLaw.ServiceLines

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive EmergencyServiceItem where
  | basic | centralID | automatic | incremental | other
  deriving Repr, DecidableEq, ToJson, FromJson
def emergencyRatesPublished : Nat → Option (Nat × Nat)
  | 2023 | 2024 => some (30,8)
  | 2025 => some (Telephone.amounts 1)
  | 2026 => some (41,5)
  | _ => none

structure CommunicationBudget where
  cost911 : Nat := 0
  cost988 : Nat := 0
  nextGenerationCents : Nat := 0
  balance911 : Nat := 0
  balance988 : Nat := 0
  projectedMonths : Nat := 0
  collected911 : Nat := 0
  collected988 : Nat := 0
  refund911 : Nat := 0
  refund988 : Nat := 0
  department911 : Nat := 0
  department988 : Nat := 0
  office911 : Nat := 0
  administration988 : Nat := 0
  fiscalStart : Nat := 0
  supplierBill : Nat := 0
  approvedPrice : Nat := 0
  priorGovernmentCompensated : Nat := 0
  localPaid : Nat := 0
  extraordinaryPrice : Nat := 0
  validatedAllCategories : Bool := false
  summaryAllRecipients : Bool := false
  agencyInformed : Bool := false
  agencyConsulted : Bool := false
  noticeAsSoonPossible : Bool := false
  priorRevenueStatement : Bool := false
  projectedStatement : Bool := false
  rationale : Bool := false
  firstSupplier : Bool := false
  firstUser : Bool := false
  regulationConsultation : Bool := false
  reportsFiled : Bool := false
  generalAppropriation : Bool := false
  equipmentBudgetAll : Bool := false
  approvedPricing : Bool := false
  approvesAllItems : Bool := false
  approvedExceptional : Bool := false
  concurred : Bool := false
  incrementalApproval : Bool := false
  earlierCost : Bool := false
  supplierOrEquipmentBill : Bool := false
  localPayment : Bool := false
  approvedLocalPlan : Bool := false
  approved531234 : Bool := false
  departmentRequest : Option California.Date := none
  supplierPlanReceived : Option California.Date := none
  planApproved : Option California.Date := none
  summaryDay : Option California.Date := none
  notificationDay : Option California.Date := none
  healthNoticeDay : Option California.Date := none
  decisionDay : California.Date := ⟨2025,1,1⟩
  disbursementDay : California.Date := ⟨2025,1,1⟩
  purpose : EmergencyServiceItem := .other
  lineCounts : List Nat := []

  deriving Repr, FromJson, ToJson

structure CommunicationsSpending where
  rate911 : Option (Nat × Nat)
  rate988 : Option (Nat × Nat)
  actualRates : Option (Nat × Nat)
  supplierReportBy : California.Date
  replyBy : Option California.Date
  effective : California.Date
  notified : Bool
  agenciesSatisfied : Bool
  summaryCompliant : Bool
  planDates : Bool
  eligibleItem : Bool
  priceCeilingCents : Nat
  supplierPaymentCents : Nat
  localReimbursementCents : Nat
  includeHealthDepartment : Bool
  priority988Cents : Nat
  shortfall988Cents : Nat
  remaining988Cents : Nat
  deriving Repr, DecidableEq, ToJson

def fundEmergencyAccess (x : CommunicationBudget) : CommunicationsSpending :=
  let d := x.decisionDay
  let y := d.year+1
  let current := d.valid && d.stamp ≥ 20260918
  let revised := x.disbursementDay.valid && x.disbursementDay.stamp ≥ 20260918
  let oct : California.Date := ⟨d.year,10,1⟩
  let timely := d.valid && d.stamp ≤ oct.stamp && x.notificationDay.any
    (fun t => t.valid && d.stamp ≤ t.stamp && t.stamp ≤ oct.stamp)
  let informed := !current || (x.agencyConsulted && x.healthNoticeDay.any (fun t =>
    t.valid && ((California.Statute.plusDays 30 t).stamp ≤ oct.stamp || x.noticeAsSoonPossible)))
  let preliminary := x.summaryAllRecipients && (!current || x.agencyInformed) && x.summaryDay.any
    (fun t => t.valid && (California.Statute.plusDays 30 t).stamp ≤ d.stamp)
  let start := x.fiscalStart-1
  let plan := x.supplierPlanReceived.any (fun p => p.valid && p.stamp ≤ 10000*start+701 &&
    x.planApproved.any (fun a => a.valid && p.stamp ≤ a.stamp && a.stamp ≤ 10000*start+1001))
  let item := x.purpose != .other &&
    (x.purpose != .incremental || (x.incrementalApproval && x.concurred))
  let approved := if x.approvedExceptional then x.extraordinaryPrice else x.approvedPrice
  let eligibleBill := x.supplierOrEquipmentBill && x.approvedPricing && plan && item && x.approvesAllItems
  let grant := Telephone.pay x.equipmentBudgetAll eligibleBill x.supplierBill 0 approved
  let reimbursement := Telephone.pay x.generalAppropriation
    (x.localPayment && x.approvedLocalPlan && item && x.approvedPricing)
    x.localPaid x.priorGovernmentCompensated approved
  let committed := x.refund988+x.department988+x.administration988
  { rate911 := if d.valid && y ≥ 2020 then Telephone.determined (x.cost911+x.nextGenerationCents) x.balance911 x.projectedMonths 80 else none
    rate988 := if !d.valid || y < 2023 then none else if y ≤ 2024 then some (8,1) else Telephone.determined x.cost988 x.balance988 x.projectedMonths 30
    actualRates := if d.valid then emergencyRatesPublished y else none
    supplierReportBy := ⟨d.year,8,1⟩
    replyBy := (x.departmentRequest.filter (·.valid)).map (California.Statute.plusDays 45)
    effective := ⟨y,1,1⟩
    notified := timely
    agenciesSatisfied := informed
    summaryCompliant := preliminary && (d.stamp > 20191001 || (x.priorRevenueStatement && x.projectedStatement && x.rationale))
    planDates := plan
    eligibleItem := item
    priceCeilingCents := approved
    supplierPaymentCents := grant
    localReimbursementCents := reimbursement
    includeHealthDepartment := revised
    priority988Cents := committed
    shortfall988Cents := committed-x.collected988
    remaining988Cents := x.collected988-committed }

def applyFundEmergencyAccess (x : CommunicationBudget) := some (fundEmergencyAccess x)
def systemGrant (price : Nat) : CommunicationBudget :=
  {decisionDay := ⟨2024,10,1⟩, disbursementDay := ⟨2025,8,1⟩, approvedPrice := price, fiscalStart := 2025,
   supplierPlanReceived := some ⟨2024,7,1⟩, planApproved := some ⟨2024,10,1⟩, supplierBill := 5200,
   equipmentBudgetAll := true, supplierOrEquipmentBill := true, approvesAllItems := true, approvedPricing := true,
   purpose := .automatic, cost911 := 8200, cost988 := 7000, projectedMonths := 200}

theorem technology_award_and_ceiling :
    (fundEmergencyAccess (systemGrant 5000)).supplierPaymentCents = 5000 ∧
    (fundEmergencyAccess {systemGrant 5000 with supplierPlanReceived := some ⟨2024,7,2⟩}).supplierPaymentCents = 0 ∧
    (fundEmergencyAccess (systemGrant 5000)).rate988 = some (6000,200) ∧
    (fundEmergencyAccess (systemGrant 5000)).actualRates = some (41,8) ∧
    (fundEmergencyAccess (systemGrant 5000)).includeHealthDepartment = false := by decide +kernel

def fund91141030Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let y := v.effective.year
  let first := y == 2020
  let rate (pair : Option (Nat × Nat)) := fractionProjection pair (fun (n,d) => (n,100*d))

  [[dateIf true v.effective, ok v.notified],
   [countIf true x.projectedMonths],
   [rate v.rate911],
   [pay (y == 2023 || y == 2024) 8],
   [rate (v.rate988.filter (fun _ => y ≥ 2025))],
   [pay true x.nextGenerationCents],
   [dateIf true v.supplierReportBy],
   [ok (x.lineCounts.length == 4), countIf (x.lineCounts.length == 4) x.lineCounts.sum],
   [day v.replyBy],
   [ok x.validatedAllCategories],
   [dateIf true ⟨y-1,10,1⟩],
   [centProjection v.actualRates (fun z => z.1 + z.2)],
   [ok v.summaryCompliant],
   [ok first],
   [ok (first && x.priorRevenueStatement)],
   [ok (first && x.projectedStatement)],
   [ok (first && x.rationale)],
   [ok first],
   [ok (first && x.firstSupplier)],
   [ok (first && x.firstUser)]]

def fund91141031Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let ok (b : Bool) := traceIf b "Applicable"

  [[dateIf v.notified v.effective],
   [ok (v.notified && v.agenciesSatisfied)]]

def fund91141135Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true x.collected911, pay true x.collected988],
   [ok x.regulationConsultation],
   [ok x.reportsFiled, ok v.includeHealthDepartment]]

def fund91141136Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let invoice (p : EmergencyServiceItem) := pay (x.purpose == p) v.supplierPaymentCents
  let older (p : EmergencyServiceItem) := pay (x.earlierCost && x.purpose == p) v.localReimbursementCents
  let localItem (p : EmergencyServiceItem) := pay (x.purpose == p) v.localReimbursementCents

  [[ok x.generalAppropriation],
   [pay x.generalAppropriation x.refund911],
   [pay x.generalAppropriation x.department911],
   [pay x.generalAppropriation x.office911],
   [pay true v.supplierPaymentCents],
   [invoice .basic],
   [invoice .centralID],
   [invoice .automatic],
   [invoice .incremental],
   [localItem .incremental],
   [pay x.earlierCost v.localReimbursementCents],
   [older .basic],
   [older .centralID],
   [older .automatic],
   [older .incremental],
   [pay true v.priority988Cents],
   [pay true x.refund988],
   [pay true x.department988],
   [pay true x.administration988],
   [pay x.approved531234 v.remaining988Cents, ok v.includeHealthDepartment]]

def fund91141137Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let invoice (p : EmergencyServiceItem) := pay (x.purpose == p) v.supplierPaymentCents

  [[pay true v.supplierPaymentCents],
   [invoice .basic],
   [invoice .centralID],
   [invoice .automatic],
   [invoice .incremental]]

def fund91141138Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true v.supplierPaymentCents],
   [ok v.planDates],
   [ok x.equipmentBudgetAll],
   [ok x.approvesAllItems],
   [pay x.approvedPricing v.priceCeilingCents],
   [pay x.approvedPricing (x.supplierBill-v.priceCeilingCents)]]

def fund91141140Rows (x : CommunicationBudget) : TradeRows :=
  let v := fundEmergencyAccess x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let localItem (p : EmergencyServiceItem) := pay (x.purpose == p) v.localReimbursementCents

  [[pay true v.localReimbursementCents],
   [localItem .basic],
   [localItem .centralID],
   [localItem .automatic],
   [localItem .incremental]]

def phonePlanningCalcRule (k : String) (x : CommunicationBudget) : Option (Resolution CommunicationsSpending) := do
  guard (["CA:41030@RTC41030.202625212","CA:41031@RTC41031.202625213","CA:41135@RTC41135.202625214","CA:41136@RTC41136.202625215","CA:41137@RTC41137.2020370262","CA:41138@RTC41138.20132885","CA:41140@RTC41140.20195440"].contains k)
  let r ← applyFundEmergencyAccess x
  return .onlyWhen true r r

theorem phonePlanningCalc_exact (k : String) (x : CommunicationBudget) (r : CommunicationsSpending) :
    resolve (phonePlanningCalcRule k) x = some r ↔ permits (phonePlanningCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PhonePlanningQuestion where
  | fund91141030 (facts : CommunicationBudget)
  | fund91141031 (facts : CommunicationBudget)
  | fund91141135 (facts : CommunicationBudget)
  | fund91141136 (facts : CommunicationBudget)
  | fund91141137 (facts : CommunicationBudget)
  | fund91141138 (facts : CommunicationBudget)
  | fund91141140 (facts : CommunicationBudget)
  deriving Repr, ToJson, FromJson

def phonePlanningPlan : PhonePlanningQuestion → Plan TradeEffect
  | .fund91141030 x => ⟨"CA:41030@RTC41030.202625212",fund91141030Rows x⟩
  | .fund91141031 x => ⟨"CA:41031@RTC41031.202625213",fund91141031Rows x⟩
  | .fund91141135 x => ⟨"CA:41135@RTC41135.202625214",fund91141135Rows x⟩
  | .fund91141136 x => ⟨"CA:41136@RTC41136.202625215",fund91141136Rows x⟩
  | .fund91141137 x => ⟨"CA:41137@RTC41137.2020370262",fund91141137Rows x⟩
  | .fund91141138 x => ⟨"CA:41138@RTC41138.20132885",fund91141138Rows x⟩
  | .fund91141140 x => ⟨"CA:41140@RTC41140.20195440",fund91141140Rows x⟩

abbrev phonePlanningRule := readPlan phonePlanningPlan
theorem phonePlanning_cases (k : String) (x : PhonePlanningQuestion) (v : Judgments TradeEffect) :
    resolve (phonePlanningRule k) x = some v ↔ permits (phonePlanningRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
