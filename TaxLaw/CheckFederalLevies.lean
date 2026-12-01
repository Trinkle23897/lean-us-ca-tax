import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalTaxBars

namespace TaxLaw.CheckFederalLevies
open Lean StatutoryCheck

open TaxCode.Individual (Filing)
open California (Date)

/-- Applying §641(b), the 2025 Form 1041 line 11 worksheet uses
    the full ordinary individual SALT limit. -/
inductive Payor where
  | person (filing : Filing) | fiduciary1041 | corporation | otherEntity
  deriving DecidableEq, Repr, ToJson, FromJson

def personalLimit : Payor → Bool
  | .person _ | .fiduciary1041 => true
  | _ => false

def separate : Payor → Bool
  | .person .mfs => true
  | _ => false

def threshold (mfs : Bool) := if mfs then 25000000 else 50000000

/-- MAGI is in cents. Work in twentieths of a cent to halve only
    AFTER applying the 30% phaseout and the $10,000 floor. -/
def cap (mfs : Bool) (magi : Int) :=
  let excess := (magi - threshold mfs).toNat
  let after := max 10000000 (40000000 - 3*excess)
  if mfs then after else 2*after

def statutoryCap (mfs : Bool) (magi : Int) :=
  if mfs then
    if magi ≤ 25000000 then 40000000
    else if magi ≥ 35000000 then 10000000
    else (115000000 - 3*magi).toNat
  else
    if magi ≤ 50000000 then 80000000
    else if magi ≥ 60000000 then 20000000
    else (380000000 - 6*magi).toNat

theorem ceiling_exact (mfs : Bool) (magi : Int) : cap mfs magi = statutoryCap mfs magi := by
  cases mfs <;> simp [cap,threshold,statutoryCap] <;> split <;> (try split) <;> omega

inductive Government where
  | stateLocalDC | possession | eligibleTribe7871 | foreign | other
  deriving DecidableEq, Repr, ToJson, FromJson

def authority : Government → SALT.Authority
  | .stateLocalDC | .possession => .statePossessionSubdivisionDC
  | .eligibleTribe7871 => .qualifiedTribe7871
  | .foreign => .foreign
  | .other => .other

inductive Assessed where
  | real (allocatedToOthersCents : Nat)
  | personal (annual adValorem : Bool)
  | income (imposedYearBegins : Nat)
  | warOrExcessProfits | transferTaxes275 | other
  deriving Repr, ToJson, FromJson

def toCategory : Assessed → SALT.PaymentKind
  | .real _ => .real
  | .personal true true => .annualAdValoremPersonal
  | .income _ => .income
  | .warOrExcessProfits => .warExcess
  | _ => .other

inductive PaidFor where
  | own
  | shareOwnedByAnother (reimbursedByHolder : Bool)
  | holdersTaxPaidByIssuer (holderReimbursedIssuer : Bool)
  deriving Repr, ToJson, FromJson

def assigned (p : Payor) : PaidFor → Bool
  | .own => true
  | .shareOwnedByAnother reimbursed => p == .corporation && !reimbursed
  | .holdersTaxPaidByIssuer reimbursed => reimbursed

structure Tax where
  imposedBy : Government
  assessed : Assessed
  paidOrAccruedInYearBeginning : Nat
  amountCents : Nat
  inBusinessOr212 : Bool
  acquisitionOrDisposition : Option Bool := none
  interestAndMaintenanceOnImprovementCents : Option Nat := none
  paidFor : PaidFor := .own
  deriving Repr, ToJson, FromJson

def assignedYear (p : Payor) (x : Tax) :=
  match x.assessed with
  | .income y =>
    if personalLimit p && x.imposedBy != Government.foreign &&
        x.paidOrAccruedInYearBeginning < 2018 && y ≥ 2018 then y
    else x.paidOrAccruedInYearBeginning
  | _ => x.paidOrAccruedInYearBeginning

def barred (x : Tax) (uses901 : Bool) :=
  let n := x.amountCents
  match x.assessed with
  | .real other => other
  | .income _ | .warOrExcessProfits =>
    if x.imposedBy == Government.foreign || x.imposedBy == Government.possession then
      SALT.denied n (.foreignOrPossessionIncome uses901) else 0
  | .transferTaxes275 => n
  | _ => 0

def allowed (p : Payor) (x : Tax) (uses901 : Bool) :=
  if assignedYear p x != 2025 || !assigned p x.paidFor then 0
  else
    let benefit := x.interestAndMaintenanceOnImprovementCents
    SALT.allowedOnBenefit (x.amountCents-barred x uses901) (benefit.getD 0) benefit.isSome

def classify (p : Payor) (sales : Bool) (x : Tax) :=
  SALT.classify (authority x.imposedBy) (toCategory x.assessed) (personalLimit p)
    x.inBusinessOr212 sales x.acquisitionOrDisposition

def destination (g : Government) (cat : SALT.PaymentKind) (limit business sales : Bool)
    (event : Option Bool) : SALT.Destination :=
  let listed := if limit then SALT.Destination.subjectTo164Limit else .current
  let property := if business then SALT.Destination.current else listed
  let residual := if event == some true then SALT.Destination.propertyCost
    else if event == some false then .reduceAmountRealized
    else if business then .current else .neither
  match g,cat with
  | .other, _ => .neither
  | .foreign, .real => if !business && limit then .neither else .current
  | .foreign, .income | .foreign, .warExcess => .current
  | .foreign, _ => residual
  | _, .real | _, .annualAdValoremPersonal => property
  | _, .income => if sales then .neither else listed
  | _, .warExcess => listed
  | _, .other => residual

theorem destination_exact (g : Government) (k : SALT.PaymentKind) (l b s : Bool) (e : Option Bool) :
    SALT.classify (authority g) k l b s e = destination g k l b s e := by
  cases g <;> cases k <;> simp [authority,SALT.classify,destination] <;> grind

def subtotal (p : Payor) (sales credit : Bool) (d : SALT.Destination) (xs : List Tax) : Nat :=
  (xs.map fun x => if classify p sales x = d then allowed p x credit else 0).sum

def statuteSubtotal (p : Payor) (sales credit : Bool) (d : SALT.Destination) (xs : List Tax) :=
  let charges := xs.filter (fun x => assignedYear p x == 2025 && assigned p x.paidFor &&
    destination x.imposedBy (toCategory x.assessed) (personalLimit p)
      x.inBusinessOr212 sales x.acquisitionOrDisposition == d)
  (charges.map fun x =>
    let usable := x.amountCents - barred x credit
    min usable (x.interestAndMaintenanceOnImprovementCents.getD usable)).sum

theorem amounts_exact (p : Payor) (sales credit : Bool) (d : SALT.Destination) (xs : List Tax) :
    subtotal p sales credit d xs = statuteSubtotal p sales credit d xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [subtotal] at ih
    simp only [subtotal,List.map_cons,List.sum_cons,ih]
    simp only [statuteSubtotal,List.filter_cons,classify,destination_exact]
    clear ih
    cases h : r.interestAndMaintenanceOnImprovementCents <;>
      simp [allowed,SALT.allowedOnBenefit,h] <;> grind

theorem phaseout_before_halving :
    cap true 27000000 = 1700000*20 ∧ cap true 34999999 = 500000*20+3 ∧
    cap true 35000000 = 500000*20 ∧ cap false 59999999 = 1000000*20+6 := by decide +kernel

end TaxLaw.CheckFederalLevies
