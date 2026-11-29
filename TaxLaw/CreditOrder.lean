import TaxLaw.LongTermCare

namespace TaxLaw.Conform
open Lean SourceReading

def individualNet (incomeTax lump excluded17560 exempt17054 : Nat) :=
  incomeTax - excluded17560 - exempt17054 + lump

def corporateBase (chap2 chap3 unrelated sTax excluded24667 : Nat) :=
  chap2+chap3+unrelated+sTax-excluded24667

theorem lump_floor (income lump excluded exempt : Nat) :
    individualNet income lump excluded exempt = max lump (income+lump-exempt-excluded) := by
  unfold individualNet; omega

/-- Selected statutory permission to cross the TMT floor in 2025.
    Codes reused after repeal cannot be interchanged. Other authority
    and the FTB order within each class require separate findings. -/
def statutoryBelow2025 (corp former : Bool) (code : String) :=
  if corp then
    if former then
      ["23601","23601.4","23601.5","23609.5","23612","23612.6","23622",
       "23623","23623.5","23625","23649"].contains code
    else
      ["23609","23610.5","23612.2","23622.7","23633","23634","23685",
       "23689","23695","23686","23687","23636","23698","23698.1","23630"].contains code
  else if former then
    ["17052.2","17052.4","17052.5","17052.13","17052.15","17053.8","17053.10",
     "17053.11","17053.17","17053.33","17053.34","17053.49","17053.70","17053.74",
     "17057","17053.86"].contains code
  else
    ["17052.12","17052.25","17053.5","17054","17054.5","17054.7","17058","17059.2",
     "17061","chapter12","19002","17053.87","17052.10","17053.98","17053.98.1",
     "17053.30"].contains code

structure Credit where
  code : String
  formerCredit : Bool
  separateBelowAuthority : Bool
  carry : Bool
  refundable : Bool

def below (corp : Bool) (c : Credit) :=
  c.separateBelowAuthority || statutoryBelow2025 corp c.formerCredit c.code

def rank (corp : Bool) (c : Credit) : Nat :=
  if corp then
    match c.code with
    | "23453" => 3
    | "23698.1" => 5
    | "18662" => 7
    | _ => if below true c then 4 else if c.carry then 2 else 1
  else
    match c.code with
    | "17054" => 0
    | "17063" => 4
    | "chapter12" => 6
    | "17052.10" => 7
    | "17053.98.1" => 10
    | "17061" | "19002" => 12
    | _ => if c.refundable then (if c.carry then 3 else 9)
           else if below false c then 5 else if c.carry then 2 else 1

def disregardedCap (claimed withIncome withoutIncome : Nat) := min claimed (withIncome-withoutIncome)
def sharedCost (credit ownCost totalCost : Nat) := (credit*ownCost,totalCost)

def passedFinalYear (overridden fiscalPartnershipOrS entityYearStartsLastOperative
    entitled ownerFirstBeginningAfterExpiry : Bool) :=
  !overridden && fiscalPartnershipOrS && entityYearStartsLastOperative &&
    entitled && ownerFirstBeginningAfterExpiry

/-- One nonrefundable credit at its proper turn. Tax remaining
    already accounts for earlier uses. 'tmtHeadroom' applies before
    the specified exempt credits. No use against AMT itself here. -/
structure Capacity2025 where
  credit : Credit
  claimed : Nat
  availableTax : Nat
  tmtHeadroom : Nat
  franchiseFloor : Nat
  remainingDisregardedCap : Option Nat

def usable (corp : Bool) (x : Capacity2025) :=
  let minimum := if corp then x.franchiseFloor else 0
  let base := min (x.availableTax-minimum) (min x.claimed (x.remainingDisregardedCap.getD x.claimed))
  if below corp x.credit then base else min base x.tmtHeadroom

def atTurn (corp : Bool) (x : Capacity2025) :=
  let used := usable corp x
  (rank corp x.credit,used,if x.credit.carry then x.claimed-used else 0)

def ordinaryOrder (corp : Bool) :=
  direct (fun x => !x.credit.refundable && !["17054","18662","19002","17061"].contains x.credit.code)
    (atTurn corp)
def orderingPIT : Article "CA:17039" := ⟨ordinaryOrder false⟩
def orderingCompany : Article "CA:23036" := ⟨ordinaryOrder true⟩

def heritage (corp : Bool) (allowedMinimumFirst : Bool) (remaining minimum claim : Nat) :=
  if allowedMinimumFirst then min claim (remaining-(if corp then minimum else 0)) else 0
def allowHeritage (corp : Bool) :=
  direct (fun x : Bool × Nat × Nat × Nat => x.1) (fun x => heritage corp x.1 x.2.1 x.2.2.1 x.2.2.2)
def naturalPIT : Article "CA:17039.1" := ⟨allowHeritage false⟩
def naturalCompany : Article "CA:23036.1" := ⟨allowHeritage true⟩

theorem two_floors (x : Capacity2025) :
    usable true x ≤ x.availableTax-x.franchiseFloor ∧
    (below true x.credit = false → usable true x ≤ x.tmtHeadroom) := by
  cases b : below true x.credit <;> simp [usable,b] <;> omega

theorem credit_loss_entity (claimed included absent : Nat) (loss : included ≤ absent) :
    disregardedCap claimed included absent = 0 := by unfold disregardedCap; omega

end TaxLaw.Conform
