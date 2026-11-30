import TaxLaw.GeneralCreditLimits
import TaxLaw.BusinessCarrySequence
import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ExpenseLaw (Baskets CreditSet IncomeLimit limit38)

-- IRC §§38(b), (d) and 46, in statutory priority order.
inductive CreditSection where
  | c47 | c48 | c48A | c48B | c48C | c48D | c48E | c51
  | c40 | c41 | c42 | c43 | c44 | c45 | c1396 | c45A
  | c45B | c45C | c45D | c45E | c45F | c45G | c40A | c45H
  | c45I | c5011 | c45J | c45K | c45L | c30B | c30C | c45N
  | c45O | c45P | c45Q | c30D | c45R | c45S | c45T | c45U
  | c40B | c45V | c45W | c45X | c45Y | c45Z | c45AA
  deriving Repr, DecidableEq, ToJson, FromJson

def priority38 : CreditSection → Nat
  | .c47 => 1
  | .c48 => 2
  | .c48A => 3
  | .c48B => 4
  | .c48C => 5
  | .c48D => 6
  | .c48E => 7
  | .c51 => 8
  | .c40 => 9
  | .c41 => 10
  | .c42 => 11
  | .c43 => 12
  | .c44 => 13
  | .c45 => 14
  | .c1396 => 15
  | .c45A => 16
  | .c45B => 17
  | .c45C => 18
  | .c45D => 19
  | .c45E => 20
  | .c45F => 21
  | .c45G => 22
  | .c40A => 23
  | .c45H => 24
  | .c45I => 25
  | .c5011 => 26
  | .c45J => 27
  | .c45K => 28
  | .c45L => 29
  | .c30B => 30
  | .c30C => 31
  | .c45N => 32
  | .c45O => 33
  | .c45P => 34
  | .c45Q => 35
  | .c30D => 36
  | .c45R => 37
  | .c45S => 38
  | .c45T => 39
  | .c45U => 40
  | .c40B => 41
  | .c45V => 42
  | .c45W => 43
  | .c45X => 44
  | .c45Y => 45
  | .c45Z => 46
  | .c45AA => 47

def creditCitation (s : CreditSection) : String :=
  match s with
  | .c47 => "US:47"
  | .c48 => "US:48"
  | .c48A => "US:48A"
  | .c48B => "US:48B"
  | .c48C => "US:48C"
  | .c48D => "US:48D"
  | .c48E => "US:48E"
  | .c51 => "US:51"
  | .c40 => "US:40"
  | .c41 => "US:41"
  | .c42 => "US:42"
  | .c43 => "US:43"
  | .c44 => "US:44"
  | .c45 => "US:45"
  | .c1396 => "US:1396"
  | .c45A => "US:45A"
  | .c45B => "US:45B"
  | .c45C => "US:45C"
  | .c45D => "US:45D"
  | .c45E => "US:45E"
  | .c45F => "US:45F"
  | .c45G => "US:45G"
  | .c40A => "US:40A"
  | .c45H => "US:45H"
  | .c45I => "US:45I"
  | .c5011 => "US:5011"
  | .c45J => "US:45J"
  | .c45K => "US:45K"
  | .c45L => "US:45L"
  | .c30B => "US:30B"
  | .c30C => "US:30C"
  | .c45N => "US:45N"
  | .c45O => "US:45O"
  | .c45P => "US:45P"
  | .c45Q => "US:45Q"
  | .c30D => "US:30D"
  | .c45R => "US:45R"
  | .c45S => "US:45S"
  | .c45T => "US:45T"
  | .c45U => "US:45U"
  | .c40B => "US:40B"
  | .c45V => "US:45V"
  | .c45W => "US:45W"
  | .c45X => "US:45X"
  | .c45Y => "US:45Y"
  | .c45Z => "US:45Z"
  | .c45AA => "US:45AA"

inductive ResearchEntity where
  | privateCorporation | sCorporation | partnership | proprietor | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure CreditLot where
  component : CreditSection
  origin : Nat
  dollars : Nat
  /-- Earliest year eligible within the lookback, including any specified-credit cutoff. -/
  firstCarryYear : Nat
  service : Option Date := none
  generated : Option Date := none
  indianCoal : Bool := false
  post2007Rehab : Bool := false
  exemptVehicle : Bool := false
  researchEntity : ResearchEntity := .other
  averageGross : Nat := 0
  researchOwnerAverage : Option Nat := none
  deriving Repr, DecidableEq, ToJson, FromJson

def researchOwnerRequired (l : CreditLot) :=
  l.researchEntity == .partnership || l.researchEntity == .sCorporation
def smallResearch (l : CreditLot) :=
  ExpenseLaw.sizeClass ⟨l.researchEntity != .other &&
    (!researchOwnerRequired l || l.researchOwnerAverage.isSome),l.averageGross,
    if researchOwnerRequired l then l.researchOwnerAverage else none⟩
def afterService (l : CreditLot) (stamp : Nat) :=
  l.service.any (fun d => d.valid && d.stamp > stamp)
def firstFourYears (l : CreditLot) :=
  l.service.any (fun d => l.generated.any (creditPeriodContains d 4))
def specified45 (l : CreditLot) :=
  l.indianCoal || (afterService l 20041022 && firstFourYears l)
def setFor (l : CreditLot) : CreditSet :=
  match l.component with
  | .c1396 => .empowermentZone
  | .c45B | .c45G | .c45R | .c45S | .c48 | .c51 => .specified
  | .c41 => smallResearch l
  | .c40 => if l.origin > 2004 then .specified else .ordinary
  | .c42 => if afterService l 20071231 then .specified else .ordinary
  | .c47 => if l.post2007Rehab then .specified else .ordinary
  | .c45 => if specified45 l then .specified else .ordinary
  | _ => .ordinary

def poolFor (l : CreditLot) : CarryPool :=
  match l.component with
  | .c40 => .secondBio40
  | .c45I => .marginal45I
  | .c30C | .c45U | .c45X | .c45Y | .c45Z | .c48 | .c48C | .c48E => .applicable6417
  | .c45 | .c45Q => if afterService l 20221231 then .applicable6417 else .ordinary
  | .c45V => if afterService l 20121231 then .applicable6417 else .ordinary
  | .c45W => if l.exemptVehicle then .applicable6417 else .ordinary
  | _ => .ordinary

def asVintage (l : CreditLot) (room : Nat) : Vintage :=
  ⟨poolFor l,l.firstCarryYear,l.origin,l.dollars,0,room⟩
def datedLot (l : CreditLot) :=
  ((!([CreditSection.c42,.c45,.c45Q,.c45V].contains l.component)) ||
    l.service.any (fun d => d.valid && d.year ≤ l.origin)) &&
  (l.component != .c45 || l.indianCoal ||
    l.generated.any (fun d => d.valid && d.year ≤ l.origin &&
       l.service.any (fun s => s.stamp ≤ d.stamp && (ISO.afterMonths s 48).valid))) &&
  (l.component != .c41 || !researchOwnerRequired l || l.researchOwnerAverage.isSome)
-- In 2025, a §40 lot can only be the surviving second-generation
-- portion after the special ordering and sunset of §40(e)(2).
def originAllowed (l : CreditLot) :=
  match l.component with
  | .c40 => l.firstCarryYear ≥ 2009 && l.origin ≤ 2024
  | .c40B => 2023 ≤ l.origin && l.origin ≤ 2024
  | .c45A => decide (l.origin ≤ 2021)
  | .c45N => 2006 ≤ l.origin && l.origin ≤ 2021
  | .c45O => 2008 ≤ l.origin && l.origin ≤ 2012
  | .c45K => 2006 ≤ l.origin && l.origin ≤ 2013
  | .c30B => 2006 ≤ l.origin && l.origin < 2025
  | .c45Y | .c45Z | .c48E => decide (l.origin ≥ 2025)
  | .c45U => decide (l.origin ≥ 2024)
  | .c45AA | .c45V | .c45W | .c45X | .c48D => decide (l.origin ≥ 2023)
  | _ => true

def validBusinessLot (l : CreditLot) :=
  originAllowed l && l.firstCarryYear ≤ l.origin && datedLot l &&
    (l.origin == 2025 || ((availableYears (asVintage l 0)).contains 2025))

def takeSet (s : CreditSet) (a : Baskets) :=
  match s with
  | .ordinary => a.ordinary
  | .empowermentZone => a.empowermentZone
  | .specified => a.specified

def basketTotal (a : Baskets) := a.ordinary+a.empowermentZone+a.specified
def lotTotal (s : List CreditLot) := (s.map CreditLot.dollars).sum
def addByPriority (x : CreditLot) : List CreditLot → List CreditLot
  | [] => [x]
  | y::ys =>
    if x.origin < y.origin || (x.origin == y.origin && priority38 x.component ≤ priority38 y.component)
    then x::y::ys else y::addByPriority x ys
def orderedFor (which : CreditSet) (s : List CreditLot) :=
  (s.filter (fun row => setFor row == which)).foldr addByPriority []

structure UsedComponent where
  lot : CreditLot
  applied : Nat
  deriving Repr, DecidableEq, ToJson

def drawCredits : Nat → List CreditLot → List UsedComponent
  | _, [] => []
  | allowed, x::xs =>
    let paid := min allowed x.dollars
    ⟨x,paid⟩ :: drawCredits (allowed-paid) xs
def paidTotal (s : List UsedComponent) := (s.map UsedComponent.applied).sum

theorem uses_exact_capacity (capacity : Nat) (s : List CreditLot) :
    paidTotal (drawCredits capacity s) = min capacity (lotTotal s) := by
  induction s generalizing capacity with
  | nil => simp [paidTotal,drawCredits,lotTotal]
  | cons x xs ih =>
    simp only [paidTotal,drawCredits,lotTotal,List.map_cons,List.sum_cons] at *
    rw [ih]
    omega

def basketsOf (lots : List CreditLot) : Baskets :=
  ⟨lotTotal (orderedFor .ordinary lots),lotTotal (orderedFor .empowermentZone lots),
   lotTotal (orderedFor .specified lots)⟩
def drawAll (lots : List CreditLot) (used : Baskets) :=
  drawCredits used.ordinary (orderedFor .ordinary lots) ++
  drawCredits used.empowermentZone (orderedFor .empowermentZone lots) ++
  drawCredits used.specified (orderedFor .specified lots)

theorem component_usage_reconciles (lots : List CreditLot) (limit : IncomeLimit) (used : Baskets)
    (result : ExpenseLaw.use38 (limit,basketsOf lots) = some used) :
    paidTotal (drawAll lots used) = basketTotal used ∧ basketTotal used ≤ limit.netIncomeTax := by
  have h := (ExpenseLaw.no_double_capacity (limit,basketsOf lots) used).mp result
  have a := uses_exact_capacity used.ordinary (orderedFor .ordinary lots)
  have b := uses_exact_capacity used.empowermentZone (orderedFor .empowermentZone lots)
  have c := uses_exact_capacity used.specified (orderedFor .specified lots)
  simp only [ExpenseLaw.Within3800,ExpenseLaw.Maximized,basketsOf] at h
  simp only [drawAll,paidTotal,List.map_append,List.sum_append,basketTotal] at *
  omega

end TaxLaw.BusinessCreditsLaw
