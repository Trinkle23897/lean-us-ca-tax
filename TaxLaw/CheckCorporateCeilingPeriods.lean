import TaxLaw.CheckCorporateLossThreshold
import TaxLaw.CheckCorporatePredecessor
import TaxLaw.CreditsOutsideAGroup
import TaxLaw.CreditAdministration

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CreditCeiling

inductive Period where
  | half | recovery | budget2024
  deriving Repr, ToJson, FromJson, DecidableEq

def forYear (p : Period) (year : Nat) :=
  match p with
  | .half => year == 2008 || year == 2009
  | .recovery => year == 2020 || year == 2021
  | .budget2024 => year == 2024 || year == 2025

def RelevantHistory (p : Period) (year : Nat) :=
  year ≤ 2025 ∧ match p with
  | .half => 2008 ≤ year ∧ year < 2010
  | .recovery => 2020 ≤ year ∧ year < 2022
  | .budget2024 => 2024 ≤ year ∧ year < 2027

theorem in_window (p : Period) (year : Nat) : forYear p year ↔ RelevantHistory p year := by
  cases p <;> simp [forYear,RelevantHistory] <;> omega

/-- The SB 122 / SB 186 percentage limit first applies in 2030. -/
def laterLimit (day : California.Date) : Outcome Unit := requireFacts (salesYear day) salesYearGap .outside
def Later (day : California.Date) (y : Outcome Unit) :=
  Supported (day.valid ∧ 20250101 ≤ day.stamp ∧ day.stamp < 20260101)
    salesYearGap (day.stamp < 20300101 ∧ y = .outside) y

theorem percentage_not_yet_effective (d : California.Date) (y : Outcome Unit) :
    laterLimit d = y ↔ Later d y := by
  unfold laterLimit Later Supported salesYear requireFacts
  simp
  grind

def after2029 := rule Later laterLimit percentage_not_yet_effective ⟨2025,1,1⟩

inductive Reporting where
  | alone | required25101 | required25110 | authorized25101_15
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Owner where
  | earnedOrCarried (amount : Nat)
  | receivedByAssignment (assignedCents : Nat)
  | partnership (distributiveShare : Nat)
  | llcAsPartnership (distributiveShare : Nat)
  | sCorpShareholder (proRataShare : Nat)
  deriving Repr, ToJson, FromJson

def ownerCents : Owner → Nat
  | .earnedOrCarried n | .receivedByAssignment n
  | .partnership n | .llcAsPartnership n | .sCorpShareholder n => n

inductive Use where
  | againstTax | irrevocableQualifiedSales6902_5 | program4Regular | program4Annual
  deriving Repr, ToJson, FromJson, DecidableEq

structure Credit where
  ownerIndex : Nat
  sectionNumber : Nat
  decimalPart : Option String
  fromFormerDifferentEnactment : Bool
  use : Use
  entitlement : Owner
  creditCapacityIgnoringThisLimitCents : Nat
  priorDenialsForSameLotUnderThisSection : List Nat
  deriving Repr, ToJson, FromJson

def identity (x : Credit) :=
  toString x.sectionNumber ++ (x.decimalPart.map ("." ++ ·)).getD ""

def chapter (company : Bool) (s : Nat) :=
  if company then 23604 ≤ s && s < 23700 else 17041 ≤ s && s ≤ 17061

def statute (p : Period) (company : Bool) (year : Nat) (x : Credit) :=
  let sectionNumber := identity x
  let fourth := if company then "23698.1" else "17053.98.1"
  match x.use with
  | .againstTax => x.fromFormerDifferentEnactment || sectionNumber != "17052.11"
  | .irrevocableQualifiedSales6902_5 =>
      !x.fromFormerDifferentEnactment && p != Period.half && ConstructionLaw.filmForSales.contains sectionNumber &&
        (!ConstructionLaw.film4.contains sectionNumber || year == 2025)
  | .program4Regular | .program4Annual =>
      !x.fromFormerDifferentEnactment && year == 2025 && sectionNumber == fourth

def exceptionList (p : Period) (company : Bool) :=
  match p with
  | .half => Conform.exceptions company .oldHalf
  | .recovery => Conform.exceptions company .early
  | .budget2024 => (Conform.exceptions company .fiveMillion).filter (· != "17052.11")

def exempted (p : Period) (company : Bool) (c : Credit) :=
  !c.fromFormerDifferentEnactment && (exceptionList p company).contains (identity c)

open ConstructionLaw (CapClass)

def treatment (p : Period) (company : Bool) (c : Credit) : CapClass :=
  if c.use == .irrevocableQualifiedSales6902_5 || !chapter company c.sectionNumber then .outside
  else if !exempted p company c then .chargeable
  else if company then .outside else if p == .half then .beforeBusiness else .afterBusiness

def WithinChapter (company : Bool) (s : Nat) :=
  (company ∧ 23604 ≤ s ∧ s ≤ 23699) ∨ (¬company ∧ 17041 ≤ s ∧ s < 17062)

def NamedException (p : Period) (company : Bool) (c : Credit) :=
  ¬c.fromFormerDifferentEnactment ∧ identity c ∈ exceptionList p company

def Subject (company : Bool) (c : Credit) :=
  WithinChapter company c.sectionNumber ∧ c.use ≠ .irrevocableQualifiedSales6902_5

def Role (p : Period) (company : Bool) (c : Credit) : CapClass → Prop
  | .outside => ¬Subject company c ∨ (company ∧ NamedException p company c)
  | .chargeable => Subject company c ∧ ¬NamedException p company c
  | .beforeBusiness => Subject company c ∧ NamedException p company c ∧ ¬company ∧ p = .half
  | .afterBusiness => Subject company c ∧ NamedException p company c ∧ ¬company ∧ p ≠ .half

theorem which_credits (p : Period) (company : Bool) (c : Credit) (v : CapClass) :
    treatment p company c = v ↔ Role p company c v := by
  have membership (s : Nat) : chapter company s ↔ WithinChapter company s := by
    cases company <;> simp [chapter,WithinChapter] <;> omega
  have names : exempted p company c ↔ NamedException p company c := by
    simp [exempted,NamedException]
  cases v <;> simp [Role,Subject,treatment,←membership,←names] <;> grind

def filmIncome : Credit := ⟨0,23698,some "1",false,.program4Annual,.earnedOrCarried 6000000,6000000,[]⟩
def regularResearch : Credit := ⟨0,23609,none,false,.againstTax,.receivedByAssignment 640000000,550000000,[]⟩

theorem published_exclusions :
    treatment .budget2024 true {regularResearch with sectionNumber := 23453} = .outside ∧
    treatment .budget2024 true {regularResearch with sectionNumber := 23610, decimalPart := some "5"} = .outside ∧
    treatment .budget2024 false {regularResearch with sectionNumber := 17052, decimalPart := some "10"} = .afterBusiness ∧
    treatment .budget2024 true filmIncome = .chargeable := by decide +kernel

end CreditCeiling
end TaxLaw.CheckCorporate
