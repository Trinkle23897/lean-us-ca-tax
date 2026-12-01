import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalDebtRestrictions
import TaxLaw.CheckFederalGroundRents

namespace TaxLaw.CheckFederalOrdinaryInterest
open Lean StatutoryCheck

open CheckFederalDebtRestrictions
open CheckFederalGroundRents (Payment)

-- Amounts at this stage are in units of 1/200 cent. The statutory
-- 6% of the sum of opening monthly balances divided by 12 is exact.
structure Installment where
  personalProperty : Bool
  serviceFrom170b1AiiSchoolForItsStudent : Bool
  providesInstallments : Bool
  carryingChargesStatedSeparately : Bool
  ascertainable : Bool
  firstDayMonthlyBalances : List Nat
  chargesAttributableThisYear : Nat
  actualInterestCents : Nat
  deriving Repr, ToJson, FromJson

def charge (z : Installment) : Nat :=
  let p : Interest.Installment :=
    ⟨z.personalProperty || z.serviceFrom170b1AiiSchoolForItsStudent,
      z.providesInstallments,z.carryingChargesStatedSeparately,z.ascertainable,
      z.firstDayMonthlyBalances,z.chargesAttributableThisYear⟩
  (Interest.impute p).getD (200*z.actualInterestCents)

def sixPercent (z : Installment) : Nat :=
  if (z.serviceFrom170b1AiiSchoolForItsStudent ∨ z.personalProperty) ∧ z.providesInstallments ∧
      z.carryingChargesStatedSeparately ∧ z.ascertainable = false ∧ z.firstDayMonthlyBalances.length ≤ 12 then
    min (200*6*z.firstDayMonthlyBalances.sum/1200) (z.chargesAttributableThisYear*200)
  else z.actualInterestCents*200

theorem annual_charges_cap (z : Installment) : charge z = sixPercent z := by
  simp only [charge,Interest.impute,sixPercent]
  split <;> simp <;> grind

inductive PaymentType where
  | actual (interestPaidOrAccrued : Nat)
  | purchase (terms : Installment)
  | rent (amount : Payment)
  deriving Repr, ToJson, FromJson

def gross : PaymentType → Nat
  | .actual v => v*200
  | .purchase z => charge z
  | .rent g => CheckFederalGroundRents.interest g * 200

noncomputable def paid : PaymentType → Nat
  | .actual v => 200*v
  | .purchase z => sixPercent z
  | .rent g => 200*CheckFederalGroundRents.rental g

theorem annual (p : PaymentType) : gross p = paid p := by
  cases p <;> simp [gross,paid,annual_charges_cap,CheckFederalGroundRents.excludes_principal,Nat.mul_comm]

inductive Underpayment where
  | individualOrPassThroughIncomeTax | corporateFederalIncomeTax
  | tradeSalesOrExcise | investorSalesOrExcise | passiveSalesOrExcise
  | s1374Or1375OrPriorCYear | transferee6901OfCCorporation
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Use where
  | tradeNotEmployee | investment | passive | home | vehicle | education221 | employment | personal
  | tax6601Estate2001 (extension6163 extension6166 deathAfter1997OrEarlyElection : Bool)
  | other6601 (tax : Underpayment) (reportable6662APortion disclosed6011 rescinded6707Ad : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Next where
  | allowedSubjectToOtherChapters | checkBusiness | checkInvestment | checkPassive469
  | checkResidence | checkVehicle | check221 | barred
  deriving Repr, DecidableEq, ToJson

def destination (corp : Bool) : Use → Next
  | .tax6601Estate2001 years special modern =>
    if special && modern then .barred
    else if years || (special && !modern) || corp then .allowedSubjectToOtherChapters else .barred
  | .other6601 tax bad disclosed withdrawn =>
    if bad && !disclosed && !withdrawn then .barred
    else match tax with
      | .individualOrPassThroughIncomeTax => .barred
      | .corporateFederalIncomeTax => if corp then .checkBusiness else .barred
      | .tradeSalesOrExcise | .s1374Or1375OrPriorCYear => .checkBusiness
      | .investorSalesOrExcise => if corp then .checkBusiness else .checkInvestment
      | .passiveSalesOrExcise => .checkPassive469
      | .transferee6901OfCCorporation => .allowedSubjectToOtherChapters
  | .tradeNotEmployee => .checkBusiness
  | .passive => .checkPassive469
  | .investment => if corp then .checkBusiness else .checkInvestment
  | .home => if corp then .checkBusiness else .checkResidence
  | .vehicle => if corp then .checkBusiness else .checkVehicle
  | .education221 => if corp then .checkBusiness else .check221
  | _ => if corp then .checkBusiness else .barred

theorem tax_debt (corporate extension6163 : Bool) :
    destination corporate (.tax6601Estate2001 extension6163 true true) = .barred ∧
    destination corporate (.other6601 .corporateFederalIncomeTax true false false) = .barred ∧
    destination true (.other6601 .corporateFederalIncomeTax true false true) = .checkBusiness ∧
    destination false (.tax6601Estate2001 true false true) = .allowedSubjectToOtherChapters := by
  simp [destination]

structure Facts where
  payment : PaymentType
  use : Use
  corporateInstrument : Option Corporation
  issue : Issue
  -- Overlaps under §§264, 265, 266, 267 or specific rules not yet
  -- removed from this payment. Enter the nonoverlapping total.
  disallowedBeforeInterestRulesCents : Nat
  deriving Repr, ToJson, FromJson

structure Amount where
  classified200ths : Nat
  beforeFurtherLimit200ths : Nat
  outsideStockBasisIncrease200ths : Nat
  apply : Next
  deriving Repr, DecidableEq, ToJson

def classify (x : Facts) : Amount :=
  let all := gross x.payment
  let net := all-200*x.disallowedBeforeInterestRulesCents
  let equity := x.corporateInstrument.map (fun q => Interest.equityInterest (terms q) net 0)
  let (remaining,basis) := equity.getD (net,0)
  let route := if registrationBar x.issue then .barred else destination x.corporateInstrument.isSome x.use
  ⟨all,if route == .barred then 0 else remaining,basis,route⟩

noncomputable def prescribed (x : Facts) : Amount := by
  classical
  let first := paid x.payment
  let claimed := first - x.disallowedBeforeInterestRulesCents*200
  let converted := match x.corporateInstrument with
    | none => (claimed,0)
    | some c => exchange c claimed
  let route := if requiredFormMissing x.issue then .barred else destination x.corporateInstrument.isSome x.use
  exact ⟨first,if route ≠ .barred then converted.1 else 0,converted.2,route⟩

theorem distinct_limits (x : Facts) (date : x.issue.date ≤ 19821231 ∨ 19830101 ≤ x.issue.date) :
    classify x = prescribed x := by
  have h := registration x.issue date
  simp only [classify,prescribed,annual]
  cases x.corporateInstrument <;> simp [unrelated_basis] <;> grind

def realDate (y : Nat) :=
  (California.Date.mk (y/10000) (y/100%100) (y%100)).valid

def valid (x : Facts) :=
  (x.issue.date ≤ 19821231 || 19830101 ≤ x.issue.date) && realDate x.issue.date &&
    x.corporateInstrument.all (fun q => q.issued == x.issue.date && !x.issue.naturalPersonIssuer) &&
    match x.payment with
    | .purchase p => p.firstDayMonthlyBalances.length ≤ 12
    | .rent p => p.redemptionCents ≤ p.paidIncludingRedemptionCents
    | .actual _ => true

def issueMessage := "核对发债主体及日期、每月期初本金、全年应计融资费用和地租赎回额"

def run (x : Facts) : Outcome Amount :=
  if valid x then .ordinary (classify x) else .needs issueMessage

def law (x : Facts) (y : Outcome Amount) :=
  (valid x = false ∧ y = .needs issueMessage) ∨ (valid x ∧ y = .ordinary (prescribed x))

theorem agrees (x : Facts) (y : Outcome Amount) : run x = y ↔ law x y := by
  unfold run law
  by_cases h : valid x
  · have d : x.issue.date ≤ 19821231 ∨ 19830101 ≤ x.issue.date := by
      simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      exact h.1.1.1
    simp [h,distinct_limits x d,eq_comm]
  · simp [h,eq_comm]

end TaxLaw.CheckFederalOrdinaryInterest
