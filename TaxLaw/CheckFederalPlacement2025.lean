import TaxLaw.CheckAlternatives
import TaxLaw.AdoptionDollars
import TaxLaw.DependentCare
import TaxLaw.EmployerServices

namespace TaxLaw.CheckFederalPlacement2025
open Lean StatutoryCheck ExclusionLaw PersonalCredit

def Allowed (p : Nat × Adoption) (v : FederalChild) : Prop :=
  ExpenseCeiling p.2 v.considered ∧ v.allowed = AllowedAdoption v.considered p.1 ∧
    v.refundable = min 5000 v.allowed ∧ v.refundable + v.nonrefundable = v.allowed

def adopted (p : Nat × Adoption) : Outcome FederalChild := .ordinary (creditPerChild p)

theorem child_agrees (p : Nat × Adoption) (y : Outcome FederalChild) :
    adopted p = y ↔ ∃ v, Allowed p v ∧ y = .ordinary v := by
  have part (a) : creditPerChild p = a ↔ Allowed p a := by
    simpa [Allowed] using refundable_limit p a
  simp [← part,adopted,eq_comm]

def tribal : Adoption := ⟨1,true,some 2025,false,true,true,.indianTribe,true,0,true,false,[]⟩
def placement := rule _ adopted child_agrees (259190,tribal)

theorem special_needs_and_phaseout :
    adopted (259190,tribal) = .ordinary ⟨17280,17280,5000,12280⟩ ∧
    adopted (299190,tribal) = .ordinary ⟨17280,0,0,0⟩ ∧
    adopted (259190,{tribal with finalYear := none}) = .ordinary ⟨0,0,0,0⟩ := by decide +kernel

/-- One service year, no carryover. Itemize expenses by provider. -/
structure Family where
  status : TaxCode.Individual.Filing
  numberWithQualifiedCare : Nat
  services : List CareEvent
  planMeets129d : Bool
  planPaid : Nat
  employeeEarnings129 : Nat
  spouseEarnings129 : Nat
  earningsLimit21 : Nat
  agiAfterBenefit : Int
  availableTax : Nat
  deriving Repr, ToJson, FromJson

def costs (x : Family) := (x.services.filter (coveredCare false)).map (·.paid) |>.sum
def assistancePlan (x : Family) : Plan :=
  ⟨x.status,x.planMeets129d,x.employeeEarnings129,x.spouseEarnings129,costs x,x.planPaid⟩

structure Charges where
  excluded : Nat
  taxable : Nat
  creditBase : Nat
  ratePercent : Nat
  usedCredit : Nat
  deriving Repr, ToJson, DecidableEq

def calculate (x : Family) : Charges :=
  let excl := excludable (assistancePlan x)
  let room := 3000 * min 2 x.numberWithQualifiedCare - excl
  let base := if x.status == .mfs then 0 else min x.earningsLimit21 (min room (costs x - excl))
  let pct := (TaxCode.Individual.D.cdccPercent2025 x.agiAfterBenefit).toNat
  ⟨excl,x.planPaid-excl,base,pct,min x.availableTax ((pct*base+50)/100)⟩

def benefit (x : Family) :=
  let cap := if x.status = .mfs then 2500 else 5000
  let earnings := if x.status = .mfj ∨ x.status = .mfs
    then min x.employeeEarnings129 x.spouseEarnings129 else x.employeeEarnings129
  if x.planMeets129d then min cap (min earnings (min x.planPaid (costs x))) else 0

def Tax (x : Family) (v : Charges) : Prop :=
  let allowed := if x.numberWithQualifiedCare = 0 then 0 else if x.numberWithQualifiedCare = 1 then 3000 else 6000
  v.excluded = benefit x ∧ v.taxable + v.excluded = x.planPaid ∧
    v.creditBase = (if x.status = .mfs then 0
      else min x.earningsLimit21 (min allowed (costs x) - v.excluded)) ∧
    v.ratePercent = 35 - min 15 ((x.agiAfterBenefit.toNat - 15000 + 1999) / 2000) ∧
    v.usedCredit = min x.availableTax ((v.ratePercent * v.creditBase + 50)/100)

theorem assistance_and_credit (x : Family) (v : Charges) : calculate x = v ↔ Tax x v := by
  have ex : excludable (assistancePlan x) = benefit x := by
    simp [excludable,assistancePlan,benefitLimit,benefit]
    grind
  have paid : benefit x ≤ x.planPaid := by simp [benefit]; grind
  have rate : (TaxCode.Individual.D.cdccPercent2025 x.agiAfterBenefit).toNat =
      35 - min 15 ((x.agiAfterBenefit.toNat - 15000 + 1999) / 2000) := by
    simp [TaxCode.Individual.D.cdccPercent2025,TaxCode.Individual.D.ceilDiv,TaxCode.Individual.D.pos]
    omega
  have limit : 3000 * min 2 x.numberWithQualifiedCare =
      if x.numberWithQualifiedCare = 0 then 0 else if x.numberWithQualifiedCare = 1 then 3000 else 6000 := by
    split <;> (first | omega | split <;> omega)
  have both (a b c : Nat) : min (a-c) (b-c) = min a b - c := by omega
  cases v
  simp [Tax,calculate,ex,rate,limit,both]
  grind

private def checkCount : Outcome Charges := .needs "Verify the qualifying individuals for the reported services."

def wages (x : Family) :=
  if x.numberWithQualifiedCare = 0 ∧ costs x > 0 then checkCount else .ordinary (calculate x)

theorem care_agrees (x : Family) (y : Outcome Charges) :
    wages x = y ↔ ((x.numberWithQualifiedCare = 0 ∧ costs x > 0) ∧ y = checkCount) ∨
      ((x.numberWithQualifiedCare > 0 ∨ costs x = 0) ∧ ∃ v, Tax x v ∧ y = .ordinary v) := by
  simp [wages,← assistance_and_credit]
  grind

def children : Family :=
  ⟨.mfj,2,[⟨8000,true,false,false,true,true,true,false,false,8,true,true,false,none,true⟩],
    true,7000,18000,12000,12000,32000,800⟩
def dayCare := rule _ wages care_agrees children

theorem limits_apply_together :
    wages children = .ordinary ⟨5000,2000,1000,26,260⟩ ∧
    wages {children with status := .mfs} = .ordinary ⟨2500,4500,0,26,0⟩ := by decide +kernel

structure Workplace where
  qualifiedFacilityCosts : Nat
  marketValue : Nat
  resourceAndReferral : Nat
  nondiscriminatoryReferral : Bool
  deriving Repr, ToJson, FromJson

structure Dollars where
  amount : Nat
  deriving Repr, ToJson, DecidableEq

def employment (x : Workplace) : Outcome Dollars :=
  .ordinary ⟨EmployerCredit.childcare 2025 false (min x.qualifiedFacilityCosts x.marketValue)
    (if x.nondiscriminatoryReferral then x.resourceAndReferral else 0)⟩

theorem employer_agrees (x : Workplace) (y : Outcome Dollars) :
    employment x = y ↔ y = .ordinary ⟨min 150000 ((25 * min x.marketValue x.qualifiedFacilityCosts +
          (if x.nondiscriminatoryReferral then 10*x.resourceAndReferral else 0)+50)/100)⟩ := by
  by_cases h : x.nondiscriminatoryReferral <;> simp [employment,EmployerCredit.childcare,h,Nat.min_comm,eq_comm]

def employer := rule _ employment employer_agrees ⟨580000,520000,10000,true⟩

end TaxLaw.CheckFederalPlacement2025
