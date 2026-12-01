import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalHomeAcquisition

namespace TaxLaw.CheckFederalHomeInterest
open Lean StatutoryCheck

open CheckFederalHomeAcquisition
open CheckFederalEnergyCosts (Period calendar Money cash cents)

structure Loans where
  period : Period
  spouseAllocation : Selection
  annualWeight : Nat
  balances : List Tranche
  mortgageCredit25Before26Cents : Nat
  premiumsCents : Nat
  deriving Repr, ToJson, FromJson

def separate (q : Loans) := q.spouseAllocation != .jointOrUnmarried

def amounts (q : Loans) :=
  (q.balances.map (segment q.spouseAllocation)).foldl Interest.Split.add {}

def table1 (d : Interest.Split) (w : Nat) (s : Bool) :=
  let line6 := min (max d.grandfather (100*w*Mortgage.oldCap s)) (d.grandfather+d.legacy)
  min (max line6 (100*w*Mortgage.newCap s)) (line6+d.modern)

def qualifiedDebt (d : Interest.Split) (w : Nat) (s : Bool) :=
  let older := min d.legacy ((if s then 50000000 else 100000000)*w-d.grandfather)
  let newer := min d.modern ((if s then 37500000 else 75000000)*w-d.grandfather-older)
  d.grandfather + older + newer

theorem reduce_each_limit (d : Interest.Split) (w : Nat) (s : Bool) :
    table1 d w s = qualifiedDebt d w s ∧
    d.grandfather ≤ table1 d w s ∧ table1 d w s ≤ d.acquired := by
  cases s <;> simp [table1,qualifiedDebt,Mortgage.oldCap,Mortgage.newCap,Interest.Split.acquired] <;> omega

structure ScheduleA where
  qualifiedAverageDebt : Money
  interestAndPointsAfterCertificate : Money
  withTable1Line14Rounding : Money
  interestOutsideMortgageLimit : Money
  premiumsNotDeducted2025Cents : Nat
  deriving Repr, DecidableEq, ToJson

def interestPaid (q : Loans) :=
  (q.balances.map fun x =>
    if securedResidence q.spouseAllocation x.home then x.interestAndPointsCents else 0).sum

def deduction (q : Loans) (d : Interest.Split) (k : Nat) : ScheduleA :=
  let nominal := cents (interestPaid q)
  let y := (cents k / cents d.size) * nominal
  let line14 := if d.size = 0 then 0 else Mortgage.allowed 1000 d.size k
  let mcc := cents q.mortgageCredit25Before26Cents
  ⟨cash (cents k / cents q.annualWeight),cash (max 0 (y-mcc)),
    cash (max 0 (nominal*cents line14/1000-mcc)),cash (nominal-y),q.premiumsCents⟩

noncomputable def prescribed (x : Loans) :=
  let d := (x.balances.map (debts x.spouseAllocation)).foldl Interest.Split.add {}
  deduction x d (qualifiedDebt d x.annualWeight (separate x))

def annual (x : Loans) :=
  let d := amounts x
  deduction x d (table1 d x.annualWeight (separate x))

theorem acquisition_only (x : Loans) : annual x = prescribed x := by
  simp only [annual,prescribed,amounts,funext (category x.spouseAllocation), (reduce_each_limit _ _ _).1]

def issue := "按计息及换贷日期拆分合格住宅、加权本金与购建改良用途，统一年权重"

def data (x : Loans) :=
  x.period.valid && x.annualWeight > 0 && x.balances.all (fun t =>
    !securedResidence x.spouseAllocation t.home ||
      (supported t && x.period.includes t.atDay && t.weight ≤ x.annualWeight)) &&
    ((amounts x).size > 0 || interestPaid x == 0)

def run (x : Loans) : Outcome ScheduleA :=
  if data x then .ordinary (annual x) else .needs issue

def law (x : Loans) (y : Outcome ScheduleA) : Prop :=
  (data x ∧ y = .ordinary (prescribed x)) ∨ (data x = false ∧ y = .needs issue)

theorem agrees (x : Loans) (y : Outcome ScheduleA) : run x = y ↔ law x y := by
  simp [run,law,acquisition_only]
  grind

def protectedLoan : Tranche :=
  ⟨⟨2025,6,30⟩,1,90000000,⟨.principal,.recorded,none,false⟩,⟨2016,6,30⟩,
    110000000,true,false,none,true,⟨2025,12,31⟩,
    [⟨⟨2023,3,1⟩,⟨2053,3,1⟩,90000000,100000000,true⟩],4500000⟩

def improvement : Tranche :=
  {protectedLoan with
    principalAtIssueCents := 10000000, balanceCents := 10000000,
    incurred := ⟨2023,3,1⟩, renewals := [], interestAndPointsCents := 500000}

def two : Loans := ⟨calendar,.jointOrUnmarried,1,[protectedLoan,improvement],120000,84000⟩

theorem mortgage_and_2025_pmi :
    run two = .ordinary ⟨⟨90000000,1⟩,⟨4380000,1⟩,⟨4380000,1⟩,⟨500000,1⟩,84000⟩ ∧
    (annual {two with balances :=
      [{protectedLoan with originalMaturity := ⟨2024,12,31⟩},improvement]}).qualifiedAverageDebt = ⟨75000000,1⟩ ∧
    (annual {two with spouseAllocation := .bothByWrittenConsent}).qualifiedAverageDebt = ⟨50000000,1⟩ ∧
    (annual {two with spouseAllocation := .separateOther}).qualifiedAverageDebt = ⟨0,1⟩ :=
  by decide +kernel

theorem tenant_and_trust_limit :
    let home : Home := ⟨.second true true 15 149,.tenantStock216 false true true,
      some (false,true),false⟩
    securedResidence .separateOther home ∧
    securedResidence .separateOther {home with atAccrual := .second true true 15 150} = false ∧
    securedResidence .separateOther {home with beneficiaryInterestsIfEstateOrTrust := some (false,false)} =
      false := by decide +kernel

end TaxLaw.CheckFederalHomeInterest
