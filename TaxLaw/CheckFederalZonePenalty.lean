import TaxLaw.CheckFederalZoneTransition

namespace TaxLaw.CheckFederalZonePenalty
open Lean StatutoryCheck

structure FundFailure where
  begins : California.Date
  returnDueYear : Nat
  daysInBreachOfPrescribedMannerOrDeadline : Option Nat
  assetsAtClose : Nat
  intentionalDisregard : Bool
  reasonableCause : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

structure Dollars where
  penalty : Nat
  deriving Repr, ToJson, DecidableEq

structure Scale where
  daily : Nat
  assetThreshold : Nat
  normalCap : Nat
  largeCap : Nat

def rates (year : Nat) (intent : Bool) : Scale :=
  if year < 2027 then
    if intent then ⟨2500,10000000,50000,250000⟩ else ⟨500,10000000,10000,50000⟩
  else if intent then ⟨2550,10230000,51000,255000⟩ else ⟨510,10230000,10000,51000⟩

def charge (x : FundFailure) : Outcome Dollars :=
  if !x.begins.valid || x.begins.year != 2025 then .needs "2025 start"
  else if x.begins.stamp ≤ 20250704 then .outside
  else if x.returnDueYear < 2025 || x.returnDueYear > 2027 then .needs "Due year"
  else if x.reasonableCause && !x.willfulNeglect then
    if x.intentionalDisregard then .needs "Incompatible findings" else .special ⟨0⟩
  else match x.daysInBreachOfPrescribedMannerOrDeadline with
    | none => .needs "Prescribed reporting obligation and duration of breach"
    | some d =>
      let s := rates x.returnDueYear x.intentionalDisregard
      let maximum := if s.assetThreshold < x.assetsAtClose then s.largeCap else s.normalCap
      .ordinary ⟨min (s.daily * d) maximum⟩

def capped (x : FundFailure) (d : Nat) (y : Outcome Dollars) : Prop :=
  let s := rates x.returnDueYear x.intentionalDisregard
  let cap := if x.assetsAtClose ≤ s.assetThreshold then s.normalCap else s.largeCap
  ∃ v, v ≤ cap ∧ v ≤ s.daily*d ∧ (v = cap ∨ v = s.daily*d) ∧ y = .ordinary ⟨v⟩

def penaltyLaw (x : FundFailure) (y : Outcome Dollars) :=
  if x.begins.valid ∧ x.begins.year = 2025 then
    if x.begins.stamp < 20250705 then y = .outside
    else if 2025 ≤ x.returnDueYear ∧ x.returnDueYear ≤ 2027 then
      if x.reasonableCause ∧ ¬x.willfulNeglect then
        if x.intentionalDisregard then y = .needs "Incompatible findings" else y = .special ⟨0⟩
      else match x.daysInBreachOfPrescribedMannerOrDeadline with
        | none => y = .needs "Prescribed reporting obligation and duration of breach"
        | some d => capped x d y
    else y = .needs "Due year"
  else y = .needs "2025 start"

theorem penalty_agrees (x : FundFailure) (y : Outcome Dollars) : charge x = y ↔ penaltyLaw x y := by
  have m (a b v : Nat) : v ≤ b ∧ v ≤ a ∧ (v = b ∨ v = a) ↔ v = min a b := by omega
  have b (a k : Nat) (A B : Nat) : (if a < k then A else B) = (if k ≤ a then B else A) := by
    split <;> split <;> omega
  have c (d : Nat) : capped x d y ↔ y = .ordinary ⟨min
    ((rates x.returnDueYear x.intentionalDisregard).daily*d)
    (if x.assetsAtClose ≤ (rates x.returnDueYear x.intentionalDisregard).assetThreshold then
      (rates x.returnDueYear x.intentionalDisregard).normalCap else
      (rates x.returnDueYear x.intentionalDisregard).largeCap)⟩ := by
    have k (a b : Nat) : (∃ v, v ≤ b ∧ v ≤ a ∧ (v = b ∨ v = a) ∧ y = .ordinary ⟨v⟩) ↔
        y = .ordinary ⟨min a b⟩ := by
      constructor
      · rintro ⟨v, v₁, v₂, v₃, h⟩
        rwa [(m a b v).mp ⟨v₁,v₂,v₃⟩] at h
      · intro h
        obtain ⟨v₁,v₂,v₃⟩ := (m a b (min a b)).mpr rfl
        exact ⟨_, v₁,v₂,v₃,h⟩
    exact k _ _
  cases h : x.daysInBreachOfPrescribedMannerOrDeadline <;>
    simp [charge, penaltyLaw, h, c, b] <;> grind

def sample : FundFailure := ⟨⟨2025,7,5⟩,2026,some 100,10000000,false,false,false⟩
def penalty := rule penaltyLaw charge penalty_agrees sample

theorem strictly_large :
    charge sample = .ordinary ⟨10000⟩ ∧
    charge {sample with assetsAtClose := 10000001} = .ordinary ⟨50000⟩ ∧
    charge {sample with assetsAtClose := 10000001, returnDueYear := 2027} = .ordinary ⟨10000⟩ ∧
    charge {sample with reasonableCause := true} = .special ⟨0⟩ ∧
    charge {sample with begins := ⟨2025,1,1⟩} = .outside := by decide +kernel

inductive Document
  | carReport | carStatement | fundReturn | investorStatement | zoneBusinessStatement
  deriving Repr, ToJson, FromJson, DecidableEq
structure Request where
  document : Document
  zoneTaxYearBegins : California.Date
  reasonableCauseShown : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def typeOfViolation : Document → Nat
  | .carReport => 6721
  | .fundReturn => 6726
  | _ => 6722

def relief (x : Request) : Outcome (Nat × Bool) :=
  let z := x.zoneTaxYearBegins
  let car := x.document == .carReport || x.document == .carStatement
  if !car && (!z.valid || z.year != 2025) then .needs "2025 start"
  else if !car && z.stamp ≤ 20250704 then .outside
  else .ordinary (typeOfViolation x.document, x.reasonableCauseShown && !x.willfulNeglect)

def waiveLaw (x : Request) (y : Outcome (Nat × Bool)) :=
  let result := .ordinary (if x.document = .fundReturn then 6726
    else if x.document = .carReport then 6721 else 6722,
    decide (¬x.willfulNeglect ∧ x.reasonableCauseShown))
  if x.document = .carReport ∨ x.document = .carStatement then y = result
  else if x.zoneTaxYearBegins.valid ∧ x.zoneTaxYearBegins.year = 2025 then
    if x.zoneTaxYearBegins.stamp ≥ 20250705 then y = result else y = .outside
  else y = .needs "2025 start"

theorem waive_agrees (x : Request) (y : Outcome (Nat × Bool)) : relief x = y ↔ waiveLaw x y := by
  cases h : x.document <;> simp [relief, waiveLaw, h, typeOfViolation] <;> grind

def waiver := rule waiveLaw relief waive_agrees ⟨.investorStatement,⟨2025,7,5⟩,true,false⟩

end TaxLaw.CheckFederalZonePenalty
