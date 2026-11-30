import TaxLaw.ShopNotice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure

inductive PrepayTest where
  | scope (quarterly : Bool)
  | estimate (measurePerMonthCents : Nat)
  | schedule (info : Installment) (mandatoryArticle1_2 : Bool)
  | credit (fellDue : Date) (prepaidCents liabilityCents : Nat)
  | writtenNotice (how : Service)
  deriving Repr, FromJson, ToJson

inductive AdvanceDuty where
  | noneHere
  | alsoLocal (part1_5 part1_6 part17Article2 : Bool)
  | returnsAndAgencyInformationPermitted (atThreshold : Bool)
  | paymentOptions (alternatives : Ways)
  | statutoryFuelException
  | dealerDiscretion (exercised : Bool)
  | sendPrescribedReportAndPaymentBy (d : Date)
  | eftArticleWithSameDueDay (d : Date)
  | quarterlyCredit (quarterEnds : Date) (credit remaining excess : Nat)
  | noticeServed (d : Date)
  deriving Repr, DecidableEq, ToJson

def consistentDealer (x : Trader) :=
  x.namedRetailFuelCents≤x.totalCents &&
  x.priorYearEligibleRetailMotorCentsExcludingSpecifiedRV≤x.priorYearTotalCents &&
  (!x.departmentGrantedDealerRelief || mayExcuse x)

def advanceSchedule (k : String) (m : Installment) (eft : Bool) :
    Option (Resolution AdvanceDuty) := do
  guard (m.monthOfSales.valid && consistentDealer m.entity)
  let t := m.entity
  let paying := reached t && eligiblePeriod m
  if k="6471" then
    return ⟨paying,exception t,.noneHere,.paymentOptions (ways m),.noneHere⟩
  if k="6471.4" then
    return .onlyWhen (t.quarterly && fuelOut t) .noneHere .statutoryFuelException
  if k="6471.6" then
    return .onlyWhen (t.quarterly && mayExcuse t) .noneHere (.dealerDiscretion t.departmentGrantedDealerRelief)
  if k="6472" then
    let due := advanceNominal m
    return ⟨paying && !exception t,eft,.noneHere,.sendPrescribedReportAndPaymentBy due,
          .eftArticleWithSameDueDay due⟩
  none

def personalOrMail : Service → Option Date
  | .uspsSealedPrepaidRecordAddress d | .personallyProperIncludingCorporateDesignee d => some d
  | _ => none

-- Former §6471.5 was renumbered §6471 effective 1986 (Stats. 1985, ch. 106).
def requiredAdvance (k : String) : ProcedureRule PrepayTest AdvanceDuty
  | .scope quarterly =>
    if k="6470" then some (.onlyWhen quarterly .noneHere (.alsoLocal true true true)) else none
  | .estimate n =>
    if k="6474" then some (.onlyWhen true .noneHere (.returnsAndAgencyInformationPermitted (n≥1700000)))
    else none
  | .schedule m eft => advanceSchedule k m eft
  | .credit d p total =>
    if k="6473" && d.valid then some (.onlyWhen true .noneHere
      (.quarterlyCredit (quarterEnd d) p (total-p) (p-total))) else none
  | .writtenNotice how =>
    if k != "6479" then none else
    match personalOrMail how with
    | none => some (.onlyWhen false .noneHere .noneHere)
    | some d => if d.valid then some (.onlyWhen true .noneHere (.noticeServed d)) else none

theorem quarter_credit (d : Date) (p t : Nat) (endDate : Date) (c r e : Nat)
    (h : resolve (requiredAdvance "6473") (.credit d p t)=some (.quarterlyCredit endDate c r e)) :
    endDate=quarterEnd d ∧ c=p ∧ t+e=c+r ∧ (e=0 ∨ r=0) := by
  simp [resolve,requiredAdvance,Resolution.result,Resolution.onlyWhen] at h
  grind

def motorDealer (eligibleCents : Nat) (grant : Bool) : PrepayTest :=
  let m := (summerBank 25).sales
  .schedule { m with entity := { m.entity with paysDMV6295:=true
                                               priorYearEligibleRetailMotorCentsExcludingSpecifiedRV:=eligibleCents
                                               priorYearTotalCents:=40000000
                                               departmentGrantedDealerRelief:=grant }} true

def pumpDealer : PrepayTest :=
  let m := (summerBank 25).sales
  .schedule {m with entity:={m.entity with prepaidFuel6480:=true, namedRetailFuelCents:=22500001}} false

theorem dealership_needs_discretion :
  resolve (requiredAdvance "6471.6") (motorDealer 30000000 false)=some .noneHere ∧
  resolve (requiredAdvance "6471.6") (motorDealer 30000001 false)=some (.dealerDiscretion false) ∧
  resolve (requiredAdvance "6471") (motorDealer 30000001 true)=some .noneHere := by decide +kernel

theorem selection_and_credit (k : String) (x : PrepayTest) (v : AdvanceDuty) :
    resolve (requiredAdvance k) x=some v ↔ permits (requiredAdvance k) x v :=
  prescribed_effect (requiredAdvance k) x v
end TaxLaw.ReturnsAndCollectionLaw
