import TaxLaw.DesignationCeiling
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
inductive CoverPart where
  | ten | administration | corporations | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Amended where
  | internalRevenue (sectionNumber : Nat)
  | reform1122h (number : Nat)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Portage where
  part : CoverPart
  publicLaw10716Section : Nat
  target : Amended
  eventDay : Date
  distribution : Bool
  trusteeTransfer : Bool
  speciallyDisplaced : Bool
  deriving Repr, ToJson, FromJson

def federalAmendment (p : Portage) : Pension.Portability :=
  let (irc,reform) := match p.target with
   | .internalRevenue i => (i,none)
   | .reform1122h n => (0,some n)
   | .other => (0,none)
  ⟨p.part != .other,p.eventDay.year,p.publicLaw10716Section,irc,reform,
    p.distribution,p.trusteeTransfer,p.speciallyDisplaced⟩

def effectiveRule (transfer : Bool) (p : Portage) : Option Bool :=
  let a := federalAmendment p
  if p.eventDay.valid then
    some ((if transfer then Pension.transfer647 a else Pension.distribution641 a) && Pension.adopted a)
  else none

def ListedProvision (transfer : Bool) (p : Portage) :=
  if transfer then
    p.publicLaw10716Section=647 ∧ p.trusteeTransfer ∧
      p.target ∈ [Amended.internalRevenue 403,.internalRevenue 457]
  else
    p.publicLaw10716Section=641 ∧ p.distribution ∧
      (p.target ∈ [Amended.reform1122h 3,.reform1122h 5] ∨
       ∃ s ∈ [72,219,401,402,403,408,415,457], p.target = .internalRevenue s)

def ExtendsAct (transfer : Bool) (p : Portage) :=
  p.part ∈ [CoverPart.ten,.administration,.corporations] ∧ 2002 ≤ p.eventDay.year ∧
   ListedProvision transfer p ∧ ¬p.speciallyDisplaced

theorem distributions_and_transfers (transfer : Bool) (p : Portage) (v : Bool) :
    effectiveRule transfer p = some v ↔ p.eventDay.valid ∧ (v ↔ ExtendsAct transfer p) := by
  have part : p.part ≠ .other ↔ p.part ∈ [CoverPart.ten,.administration,.corporations] := by
    cases p.part <;> simp
  cases transfer <;> cases h:p.target <;>
    simp [effectiveRule,ExtendsAct,ListedProvision,Pension.transfer647,Pension.distribution641,
      Pension.adopted,federalAmendment,h] <;> grind

def coveredAfter (t : Bool) : Portage :=
  ⟨.ten,if t then 647 else 641,if t then .internalRevenue 457 else .reform1122h 5,
    ⟨2002,1,1⟩,!t,t,false⟩

/-- Four routes under §414(d). For tribal plans the final test
    applies separately to every participant's services. -/
structure TribalService where
  employeeOfThatEntity : Bool
  substantiallyAllEssentialAndNoncommercial : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Sponsor where
  | usStateLocalOrInstrumentality (establishedAndMaintainedForEmployees : Bool)
  | railroad (act1935or1937 appliesRequiredFinance : Bool)
  | international (immuneFromTaxIOIA : Bool)
  | recognizedTribeSubdivisionOrAgency (establishedAndMaintained : Bool) (allParticipants : List TribalService)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def government : Sponsor → Bool
  | .usStateLocalOrInstrumentality e | .international e => e
  | .railroad a f => a && f
  | .recognizedTribeSubdivisionOrAgency e ps =>
    e && ps.all (fun s => s.employeeOfThatEntity && s.substantiallyAllEssentialAndNoncommercial)
  | .other => false

def Governmental (g : Sponsor) :=
  g = .usStateLocalOrInstrumentality true ∨ g = .international true ∨ g = .railroad true true ∨
    ∃ ps, g = .recognizedTribeSubdivisionOrAgency true ps ∧
      ∀ p ∈ ps, p.employeeOfThatEntity ∧ p.substantiallyAllEssentialAndNoncommercial

theorem all_tribal_participants (g : Sponsor) (v : Bool) :
    some (government g) = some v ↔ (v ↔ Governmental g) := by
  have h : government g ↔ Governmental g := by
    cases g <;> simp [government,Governmental,and_assoc]
  cases v <;> grind
end TaxLaw.RetirementLaw
