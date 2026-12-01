import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalEnergyProofs
open Lean StatutoryCheck

open CheckFederalEnergyCosts
open California (Date)

-- A 2025 IRS registration can reach back to December 31 if a timely
-- valid application and agreement were filed by April 30. Suspension
-- or revocation at production (including during appeal) still controls.
structure Manufacturer where
  application : Date
  irsValidated : Option Date
  assignedCode : String
  agreementAssignsUniqueNumbers : Bool
  agreementLabelsAsRequired : Bool
  agreementReportsAsRequired : Bool
  interruptedAtProduction : Bool
  deriving Repr, ToJson, FromJson

def registered (m : Manufacturer) (made : Date) :=
  m.agreementAssignsUniqueNumbers && m.agreementLabelsAsRequired && m.agreementReportsAsRequired &&
    !m.interruptedAtProduction && m.irsValidated.any (fun d =>
      d.stamp ≤ made.stamp || (m.application.stamp ≤ 20250430 && 20241231 ≤ made.stamp))

def effective (m : Manufacturer) (made : Date) : Prop :=
  ∃ d ∈ m.irsValidated, ((made.stamp ≥ 20241231 ∧ m.application.stamp < 20250501) ∨
    made.stamp ≥ d.stamp) ∧ m.agreementAssignsUniqueNumbers ∧ m.agreementReportsAsRequired ∧
    m.agreementLabelsAsRequired ∧ m.interruptedAtProduction = false

theorem registration_exact (m : Manufacturer) (d : Date) (h : m.application.valid) :
    registered m d = true ↔ effective m d := by
  have k : ¬(20250430 < m.application.stamp ∧ m.application.stamp < 20250501) := by
    simp [Date.valid, Date.stamp] at *; grind
  cases e : m.irsValidated <;> simp [registered,effective,e] <;> grind

-- For specified property, a reported PIN or the IRS-assigned QMID
-- on the return or its attachment suffices in 2025. The QM code is
-- enough for enabling property. Only the outdoor heat-pump unit is
-- subject to separate labeling.
structure Display where
  producer : Manufacturer
  made : Date
  qmidReported : String
  itemPinAssignedByQM : Option String
  itemPinOnReturn : Option String
  deriving Repr, ToJson, FromJson

def codeChar (c : Char) :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'Z' && c != 'I' && c != 'O')

def validCode (s : String) := s.length == 4 && s.toList.all codeChar

def properPIN (m : Display) :=
  m.itemPinAssignedByQM.any fun s =>
    s.length == 17 && s.toList.all codeChar && s.toList.take 4 == m.producer.assignedCode.toList &&
      s.toList[5]? != some '0' && m.itemPinOnReturn == some s

def identity (m : Display) :=
  registered m.producer m.made && validCode m.producer.assignedCode &&
    (m.qmidReported == m.producer.assignedCode || properPIN m)

def credential (m : Display) : Prop :=
  effective m.producer m.made ∧ validCode m.producer.assignedCode ∧
  (properPIN m ∨ m.producer.assignedCode = m.qmidReported)

theorem identity_exact (m : Display) (h : m.producer.application.valid) :
    identity m = true ↔ credential m := by
  simp [identity,credential,registration_exact _ _ h]
  grind

structure Audit where
  inspectionAndWrittenReport : Bool
  significantAndCostEffectiveImprovements : Bool
  energyAndCostSavingsForEach : Bool
  performedOrSupervisedByAuditor : Bool
  doeProgramCertificationCurrent : Bool
  programNameAndAttestation : Bool
  auditorNameAndTaxIdentifier : Bool
  signedReportRetained : Bool
  informationFiled5695 : Bool
  deriving Repr, ToJson, FromJson

def evidenced (a : Audit) :=
  a.inspectionAndWrittenReport && a.significantAndCostEffectiveImprovements &&
    a.energyAndCostSavingsForEach && a.performedOrSupervisedByAuditor &&
    a.doeProgramCertificationCurrent && a.programNameAndAttestation &&
    a.auditorNameAndTaxIdentifier && a.signedReportRetained && a.informationFiled5695

inductive Fuel where | gas | propane | oil | other
  deriving Repr, ToJson, FromJson, DecidableEq

-- Each eligible gallon is classified only once, even if multiple
-- Code provisions would describe the same fuel.
structure Rating where
  star2021 : Bool
  diesel40A : Nat
  secondGeneration40 : Nat
  transport45Z : Nat
  manufacturerRatedVolume : Nat
  deriving Repr, ToJson, FromJson

def blend (r : Rating) :=
  r.star2021 && 0 < r.manufacturerRatedVolume &&
    r.manufacturerRatedVolume ≤ 5*(r.diesel40A+r.secondGeneration40+r.transport45Z)

inductive Work where
  | barrier (reducesHeat iecc2021 : Bool)
  | window (energyStarMostEfficient : Bool)
  | exteriorDoor (energyStar : Bool)
  | heatPump (waterHeater electricOrGas ceeTier : Bool)
  | centralAir (ceeTier : Bool)
  | waterHeater (fuel : Fuel) (ceeTier : Bool)
  | furnaceOrBoiler (fuel : Fuel) (ceeTier : Bool) (otherRating : Rating)
  | biomass (heatAirOrWater : Bool) (higherHeatingValueBps : Nat)
  | audit (a : Audit)
  deriving Repr, ToJson, FromJson

inductive Line where
  | barrier | window | door | pumpAndBiomass | centralAir | water | furnace | panel | audit
  deriving Repr, DecidableEq

def line : Work → Line
  | .barrier .. => .barrier
  | .window .. => .window
  | .exteriorDoor .. => .door
  | .heatPump .. | .biomass .. => .pumpAndBiomass
  | .centralAir .. => .centralAir
  | .waterHeater .. => .water
  | .furnaceOrBoiler .. => .furnace
  | .audit .. => .audit

def envelope (k : Line) := k == .barrier || k == .window || k == .door

def performance : Work → Bool
  | .barrier reduces iecc => reduces && iecc
  | .window e | .exteriorDoor e | .centralAir e => e
  | .heatPump _ gasOrElectric tier => gasOrElectric && tier
  | .waterHeater fuel tier => fuel != .other && tier
  | .furnaceOrBoiler fuel tier r =>
    (fuel != .other && tier) || (fuel == .oil && blend r)
  | .biomass heats n => heats && 7500 ≤ n
  | .audit a => evidenced a

def certified : Work → Prop
  | .barrier purpose iecc => iecc ∧ purpose
  | .window e | .exteriorDoor e | .centralAir e => e
  | .heatPump _ gasOrElectric tier => tier ∧ gasOrElectric
  | .waterHeater fuel tier => tier ∧ (fuel = .gas ∨ fuel = .oil ∨ fuel = .propane)
  | .furnaceOrBoiler fuel tier r =>
    (tier ∧ (fuel = .gas ∨ fuel = .oil ∨ fuel = .propane)) ∨
    (fuel = .oil ∧ r.star2021 ∧ 0 < r.manufacturerRatedVolume ∧
      (r.diesel40A+r.secondGeneration40+r.transport45Z)*100 ≥ 20*r.manufacturerRatedVolume)
  | .biomass heats n => heats ∧ 3*10000 ≤ 4*n
  | .audit a =>
    a.inspectionAndWrittenReport ∧ a.significantAndCostEffectiveImprovements ∧
    a.energyAndCostSavingsForEach ∧ a.performedOrSupervisedByAuditor ∧
    a.doeProgramCertificationCurrent ∧ a.programNameAndAttestation ∧
    a.auditorNameAndTaxIdentifier ∧ a.signedReportRetained ∧ a.informationFiled5695

theorem performance_exact (k : Work) : performance k = true ↔ certified k := by
  cases k with
  | waterHeater f e => cases f <;> simp [performance,certified]
  | furnaceOrBoiler f e r => cases f <;> simp [performance, certified,blend] <;> grind
  | _ => simp [performance,certified,evidenced,and_comm,and_assoc] <;> grind

def irs (dayFiled : Date) : Manufacturer :=
  ⟨dayFiled,some ⟨2025,5,22⟩,"T9Y8",true,true,true,false⟩

def exampleID : Display := ⟨irs ⟨2025,4,30⟩,⟨2025,2,28⟩,"T9Y8",none,none⟩

theorem transition_and_original_code :
    identity exampleID = true ∧ identity {exampleID with producer := irs ⟨2025,5,1⟩} = false ∧
    identity {exampleID with qmidReported := "T9Y9"} = false := by decide +kernel

end TaxLaw.CheckFederalEnergyProofs
