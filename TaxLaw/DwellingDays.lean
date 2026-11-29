import TaxLaw.PassiveRules

namespace TaxLaw.Dwelling
open Lean

def equityAgreement (undividedQualifiedOwners years : Nat)
    (wholeIncludingLand principalRight obligatedToPayAnotherOwner : Bool) :=
  undividedQualifiedOwners ≥ 2 && years > 50 && wholeIncludingLand &&
    principalRight && obligatedToPayAnotherOwner

/-- A homeowner day immediately before or after the specified
    continuous letting period may be disregarded for (c)(5) ONLY. -/
def outsideQualifiedPeriod (principal onBefore onAfter beginThisYear endThisYear fairHeld
    soldOrExchangedAtEnd : Bool) (consecutiveMonths : Nat) :=
  principal && fairHeld && (if 12 ≤ consecutiveMonths then
      (beginThisYear || endThisYear) && (onBefore || onAfter)
    else beginThisYear && soldOrExchangedAtEnd && onBefore)

/-- A row stands for distinct days with the same use, on a single
    portion of a dwelling. Owner includes an S corporation shareholder.
    Count ANY part of a day. Shared-equity price reflects ownership
    and market conditions at entry. 'personalApartFromLetting' also
    covers owner use during a paid rental. -/
structure Day where
  count : Nat
  actuallyLet : Bool := false
  fairPrice : Bool := false
  personalApartFromLetting : Bool := false
  tenantOwner : Bool := false
  tenantFamily267 : Bool := false
  exchangeHomes : Bool := false
  occupiedBelowMarket : Bool := false
  employee119 : Bool := false
  tenantPrincipal : Bool := false
  sharedEquity : Bool := false
  substantiallyFullTimeRepairOnly : Bool := false
  principalOutsidePeriod : Bool := false
  deriving Repr, ToJson, FromJson

def fair (d : Day) := d.actuallyLet && d.fairPrice

def principalException (d : Day) :=
  fair d && d.tenantPrincipal && (!d.tenantOwner || d.sharedEquity)

def personal (d : Day) :=
  !d.substantiallyFullTimeRepairOnly &&
    (d.personalApartFromLetting ||
     (!principalException d &&
      (d.tenantOwner || d.tenantFamily267 || d.exchangeHomes ||
       ((d.occupiedBelowMarket || (d.actuallyLet && !d.fairPrice)) && !d.employee119))))

def usedAsHome (privateDays rentalDays : Nat) :=
  14 < privateDays && rentalDays < 10*privateDays

theorem strict_residence (p r : Nat) :
    usedAsHome p r = true ↔ 14 < p ∧ 10*p > r := by simp [usedAsHome]

structure Calendar where
  actual : Nat
  privateDays : Nat
  privateForLimit : Nat
  fairForResidence : Nat
  fairForExpenses : Nat
  allUsed : Nat
  deriving DecidableEq, Repr, ToJson

def total (ds : List Day) (filterDay : Day → Bool) := ((ds.filter filterDay).map Day.count).sum

def calendar (ds : List Day) : Calendar :=
  ⟨total ds Day.actuallyLet, total ds personal,
   total ds (fun d => personal d && !d.principalOutsidePeriod),
   total ds (fun d => fair d && !personal d),
   total ds fair, total ds (fun d => personal d || fair d)⟩

def residence (a : Calendar) := usedAsHome a.privateDays a.fairForResidence
def limited (a : Calendar) := usedAsHome a.privateForLimit a.fairForResidence
def excluded (a : Calendar) := residence a && a.actual < 15

/-- Use the exact day ratio until the whole-dollar line.
    Idle days are omitted from both counts. -/
def splitExpense (a : Calendar) (expense : Nat) :=
  if a.privateDays == 0 then expense
  else min expense ((expense*a.fairForExpenses+a.allUsed/2)/a.allUsed)

def marketLet (n : Nat) : Day := {count := n, actuallyLet := true, fairPrice := true}
def ownUse (n : Nat) : Day := {count := n, personalApartFromLetting := true}

def beach := [marketLet 83, {marketLet 2 with personalApartFromLetting := true},ownUse 14,{count := 7}]

theorem paid_weekend :
    calendar beach = ⟨85,16,16,83,85,99⟩ ∧
    residence (calendar beach) = true ∧ splitExpense (calendar beach) 9900 = 8500 := by decide +kernel

theorem family_home :
    let d := {marketLet 30 with tenantFamily267 := true,tenantPrincipal := true}
    personal d = false ∧ personal {d with tenantOwner := true} = true ∧
      personal {d with tenantOwner := true,sharedEquity := true} = false := by decide +kernel

theorem fourteen_not_alone :
    excluded (calendar [marketLet 14,ownUse 14]) = false ∧
    excluded (calendar [marketLet 14,ownUse 15]) = true ∧
    excluded (calendar [marketLet 15,ownUse 15]) = false ∧
    residence (calendar [marketLet 160,ownUse 16]) = false := by decide +kernel

end TaxLaw.Dwelling
