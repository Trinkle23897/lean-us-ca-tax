import TaxLaw.DaysAtClosing
import TaxLaw.CountyRemittance
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open TaxCode.Individual (Filing)
-- Personal domestic charge paid under a settled cash-method classification.
-- A maintenance/interest allocation must be supported by evidence.
inductive Cost where
  | uniformRealLevy
  | localCapitalBenefit (documentedMaintenanceRepairInterestCents : Nat)
  | buyerSellerShareOfOther
  | specificService | escrow | trade | unresolved
  deriving Repr,ToJson,FromJson
structure Remittance where
  date : Date
  cost : Cost
  paidCents : Nat
  deriving Repr,ToJson,FromJson
def countPaid (x : Remittance) : Option Nat :=
  if !x.date.valid then none else
  let tax := if x.date.year == 2025 then x.paidCents else 0
  match x.cost with
  | .uniformRealLevy => some tax
  | .localCapitalBenefit n =>
    if n ≤ x.paidCents then some (SALT.allowedOnBenefit tax n true) else none
  | .trade | .unresolved => none
  | _ => some 0
def CoveredLevy (x : Remittance) (n : Nat) :=
   match x.cost with
   | .uniformRealLevy => n = if x.date.year = 2025 then x.paidCents else 0
   | .localCapitalBenefit a => a ≤ x.paidCents ∧ n = if x.date.year = 2025 then a else 0
   | .trade | .unresolved => False
   | _ => n = 0
theorem components_paid (x : Remittance) (n : Nat) :
    countPaid x = some n ↔ x.date.valid ∧ CoveredLevy x n := by
  unfold countPaid CoveredLevy
  cases x.date.valid <;> cases x.cost <;> simp [SALT.allowedOnBenefit] <;> grind
-- One line for each actual payment. Deposits still held in escrow
-- are excluded before the collector's payment records are considered.
def generalTax (r : Parcel.Remitted) : Remittance :=
  ⟨r.paidToCollector,.uniformRealLevy,r.basicTaxCents+r.debtTaxCents⟩
def special (r : Parcel.Remitted) : Remittance :=
  ⟨r.paidToCollector,.localCapitalBenefit r.deductibleMaintenanceInterestCents,
                    r.deductibleMaintenanceInterestCents+r.nondeductibleChargesCents⟩
def during (d : Date) (n : Nat) := if d.year = 2025 then n else 0
def allowedBasic (r : Parcel.Remitted) := during r.paidToCollector (r.basicTaxCents+r.debtTaxCents)
def allowedExtra (r : Parcel.Remitted) := during r.paidToCollector r.deductibleMaintenanceInterestCents
theorem outlays (r : Parcel.Remitted) (h : r.paidToCollector.valid) :
    countPaid (generalTax r) = some (allowedBasic r) ∧ countPaid (special r) = some (allowedExtra r) := by
  simp [components_paid,CoveredLevy,generalTax,special,allowedBasic,allowedExtra,during,h]
theorem real_line (rs : List Parcel.Remitted) :
    ((rs.map allowedBasic).sum + (rs.map allowedExtra).sum + 50)/100 = Parcel.paidDollars rs := by
  have eq : (rs.map allowedBasic).sum + (rs.map allowedExtra).sum = Parcel.paidEligible rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      by_cases y : r.paidToCollector.year = 2025 <;>
       simp [allowedBasic,allowedExtra,Parcel.paidEligible,Parcel.allowedComponents,Parcel.entries25,
             during,y] at * <;> omega
  simp only [eq,Parcel.paidDollars]

def stateColumn (x : SALT.Ledger) := (SALT.split x).stateBeforeLimit
theorem leave_income_out (x : SALT.Ledger) (n : Nat) :
   some (stateColumn x) = some n ↔
     n = x.foreignReal+x.annualAdValoremPersonal+x.domesticRealOther+
              (x.domesticTransfer.map SALT.prorated).getD 0 := by
  simp only [stateColumn,SALT.split,Option.some.injEq];omega

structure FiveE where
  status : Filing
  modifiedAGI : Int
  paid : SALT.Ledger
  deriving Repr,ToJson,FromJson
def deduct5e (x : FiveE) :=
  let cap := OptionalSales.cap2025 x.status x.modifiedAGI
  let before := (SALT.split x.paid).federalBeforeCap
  (cap.toNat,min cap.toNat before)
theorem final_salt (x : FiveE) (p : Nat × Nat) :
    some (deduct5e x) = some p ↔
      p.1 = (TaxCode.Individual.B.saltCap x.status x.modifiedAGI).toNat ∧
      p.2 = min ((SALT.split x.paid).chosenIncomeOrSales + stateColumn x.paid - x.paid.foreignReal) p.1 := by
  cases p
  simp only [deduct5e,OptionalSales.irs_equals_federal,stateColumn,SALT.split,Option.some.injEq,Prod.mk.injEq]
  omega

structure ItemLimit where
  status : Filing
  federalAGI : Int
  itemizedTotal : Nat
  excludedFromLimiter : Nat
  deriving Repr,ToJson,FromJson
def caReduction (x : ItemLimit) :=
  California.limitation x.status x.federalAGI x.itemizedTotal x.excludedFromLimiter
theorem smaller_limit (x : ItemLimit) (v : Int) :
    some (caReduction x) = some v ↔
    let over := California.percent (California.pos (x.federalAGI - California.threshold x.status)) 6
    let target := California.percent (California.pos ((x.itemizedTotal:Int)-x.excludedFromLimiter)) 80
    (target ≤ over ∧ v = target) ∨ (over < target ∧ v = over) := by
  simp only [caReduction,California.limitation,Option.some.injEq];omega
end TaxLaw.RealLaw
