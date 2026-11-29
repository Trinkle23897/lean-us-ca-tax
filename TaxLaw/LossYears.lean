import TaxLaw.LossLimits
import TaxLaw.Company

namespace TaxLaw.Loss
open Lean

/-- §172(b). Years are consecutive calendar taxable years. Carryback
    election validity and §965/REIT exclusions are determined separately.
    Pre-2018 *backward* elections require the historical law. -/
def oldLimit (year : Nat) (nonLife : Bool) : Option Nat :=
  if nonLife || year < 2018 then some (year+20) else none

structure Back where
  years : Nat
  regular : Nat
  farm : Nat
  forwardOnly : Nat
  deriving DecidableEq, Repr, ToJson

def usBack (yr total farmOnly : Nat) (nonLife reit waived : Bool) : Option Back :=
  if yr < 2018 then none else
  let farm := min total farmOnly
  if waived || (yr < 2021 && reit) then some ⟨0,0,0,total⟩
  else if yr < 2021 then some ⟨5,total,0,0⟩
  else if nonLife then some ⟨2,total,0,0⟩
  else some ⟨if farm = 0 then 0 else 2,0,farm,total-farm⟩

theorem recent_farming (y total farmOnly : Nat) (since : y ≥ 2021) :
    let f := min total farmOnly
    usBack y total farmOnly false false false = some ⟨if f = 0 then 0 else 2,0,f,total-f⟩ ∧
      usBack y total farmOnly false false true = some ⟨0,0,0,total⟩ ∧
      oldLimit y false = none ∧ oldLimit y true = some (y+20) := by
  simp [usBack,oldLimit,show ¬ y < 2018 by omega,show ¬ y < 2021 by omega]

def caBackPercent (y : Nat) :=
  if y = 2013 then 50 else if y = 2014 then 75 else if 2015 ≤ y ∧ y < 2019 then 100 else 0

def caPeriod (year activeOrdinal : Nat) (under11 : Bool) :=
  if year < 1987 then 0 else if year < 1994 && under11 then 10
  else if year < 2000 then (if year ≥ 1994 ∧ 1 ≤ activeOrdinal ∧ activeOrdinal ≤ 3
    then 9-activeOrdinal else 5)
  else if year < 2008 then 10 else 20

def rate (y : Nat) := if y < 1987 then 0 else if y < 2000 then 50 else
  if y < 2002 then 55 else if y < 2004 then 60 else 100

def californiaBack (lossYear receiveYear amount : Nat) (timelyWaived : Bool) :=
  if !timelyWaived && receiveYear ≥ 2011 && receiveYear < lossYear && lossYear ≤ receiveYear+2
  then (amount*caBackPercent lossYear+50)/100 else 0

theorem state_window (v y a ord : Nat) (court no : Bool) (recent : 2019 ≤ v) :
    californiaBack v y a no = 0 ∧ caPeriod v ord court = 20 ∧ rate v = 100 := by
  have h : caBackPercent v = 0 := by unfold caBackPercent; grind
  simp [californiaBack,h,caPeriod,rate,show ¬ v < 1987 by omega,show ¬ v < 1994 by omega,
    show ¬ v < 2000 by omega,show ¬ v < 2008 by omega,show ¬ v < 2002 by omega,show ¬v < 2004 by omega]

/-- Net business income here includes direct or indirect pass-through,
    rental and farming income. MAGI is measured before NOL. A budget
    release is effective only with both the determination and legislation. -/
structure Test where
  corporate : Bool
  businessOrIncomeSubjectToTax : Int
  magiOrPreapportioned : Int
  financeSufficientByMay14 : Bool
  budgetActRelease : Bool
  deriving Repr, ToJson, FromJson

def jointTest (t : Test) :=
  t.businessOrIncomeSubjectToTax ≥ 1000000 && (t.corporate || t.magiOrPreapportioned ≥ 1000000)

def blocked (year : Nat) (protectedLoss : Bool) (t : Test) : Bool :=
  !protectedLoss &&
    if 2002 ≤ year ∧ year < 2004 then true
    else if 2008 ≤ year ∧ year < 2010 then decide (t.businessOrIncomeSubjectToTax ≥ 500000)
    else if 2010 ≤ year ∧ year < 2012 then decide (t.magiOrPreapportioned ≥ 300000)
    else if 2020 ≤ year ∧ year < 2022 then jointTest t
    else if 2024 ≤ year ∧ year < 2027 then
      jointTest t && !(year ≥ 2025 && t.financeSufficientByMay14 && t.budgetActRelease)
    else false

theorem individual_iff (b m : Int) :
    blocked 2025 false ⟨false,b,m,false,false⟩ = true ↔ b ≥ 1000000 ∧ m ≥ 1000000 := by
  simp [blocked,jointTest]

theorem corporate_iff (b m : Int) :
    blocked 2025 false ⟨true,b,m,false,false⟩ = true ↔ b ≥ 1000000 := by
  simp [blocked,jointTest]

theorem budget_and_disaster (t : Test) (year : Nat) :
    blocked year true t = false ∧
    (blocked 2025 false t = true ↔ jointTest t = true ∧
      (t.financeSufficientByMay14 = false ∨ t.budgetActRelease = false)) := by
  simp [blocked]

def historical (lossYear : Nat) (denied2002 denied2008 denied2020 : Bool) : Nat :=
  (if denied2002 then min 2 (2003-lossYear) else 0) +
  (if denied2008 then min 4 (2011-lossYear) else 0) +
  (if denied2020 then min 3 (2022-lossYear) else 0)

theorem extension_once (lossYear : Nat) (a b d : Bool) :
    historical lossYear a b d ≤ 9 ∧
      Corp.extensionYears lossYear false = 0 ∧
      Corp.extensionYears lossYear true = min 3 (2026-lossYear) := by
  simp only [historical,Corp.extensionYears]; grind

/-- Qualification is tested for the trade or business, including the
    S corporation or partnership itself. Values at first-use year-end,
    after removing seller inventory unless inventory of the buyer too.
    Transfers without consideration and changes of form count. -/
structure Business where
  year : Nat
  commencedInState : Nat
  acquiredInState : Nat
  allAssets : Nat
  sameSICDivisionInLast36Months : Bool
  special1997IndustryNoApprovedProduct : Bool
  receiptsLessReturns : Nat

def firstYears (b : Business) :=
  b.year ≥ 1994 && b.commencedInState ≤ b.year && b.year < b.commencedInState+3 &&
   ((b.commencedInState ≥ 1994 && 5*b.acquiredInState ≤ b.allAssets &&
        !b.sameSICDivisionInLast36Months) || (b.year ≥ 1997 && b.special1997IndustryNoApprovedProduct))

def vintageClass (b : Business) :=
  if firstYears b then 1 else if b.year ≥ 1994 && b.receiptsLessReturns < 1000000 then 2 else 0

/-- Absorb the reduced general portion before the full portion. -/
def refundClass (b : Business) (after469 netOperatingLoss : Nat) : Nat × Nat :=
  let full := if vintageClass b > 0 then min netOperatingLoss after469 else 0
  (((netOperatingLoss-full)*rate b.year+50)/100,full)

theorem historical_split (b : Business) (special all : Nat) (y : b.year ≥ 2004) :
    let pair := refundClass b special all
    pair.1+pair.2 = all ∧ (firstYears b = true → vintageClass b = 1) := by
  have r : rate b.year = 100 := by unfold rate; grind
  simp only [refundClass,r]
  constructor
  · split <;> omega
  · simp [vintageClass]; grind

end TaxLaw.Loss
