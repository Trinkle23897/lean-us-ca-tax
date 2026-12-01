import TaxLaw.CheckCorporateMinimumFacts

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

structure MinimumYear where
  classification : Classification
  contact : Contacts
  enrollments : List Enrollment
  priorPeriods : List EarlierPeriod
  creditUnion : Bool
  cooperative : Option Cooperative
  firstYearException : Option FirstYearException
  reorganizedSolelyToAvoidMinimum : Bool
  principalBusinessAtFormation : Mining
  oldDomestic1905bFiling : Option Date
  operatedAfterOldFiling : Bool
  previousFinalReturn : Option EnterpriseLaw.FinalTax
  armedForces : Option Service
  deriving Repr, ToJson, FromJson

def minimumGaps := "California contacts, dates, prior taxable periods and final filing records"

def annualRecords (p : MinimumYear) :=
  supportsContact p.contact && p.enrollments.all Enrollment.ready &&
    p.priorPeriods.all (fun t => t.period.ordered && t.period.last.stamp < p.contact.year.first.stamp) &&
    p.oldDomestic1905bFiling.all Date.valid && p.previousFinalReturn.all EnterpriseLaw.goodFinal

def exposed (p : MinimumYear) :=
  p.classification == .corporation &&
    (doing p.contact || p.enrollments.any (windowApplies · p.contact.year))

def Exposure (p : MinimumYear) :=
  p.classification = .corporation ∧
    ((∃ r ∈ p.enrollments, WindowApplies r p.contact.year) ∨ Business p.contact)

theorem state_link (p : MinimumYear) : exposed p ↔ Exposure p := by
  simp [exposed, Exposure, doing_business, earlier_start_later_stop, or_comm]

def newFiler (p : MinimumYear) :=
  p.enrollments.any (fun r => 20000101 ≤ r.entered.stamp && r.entered.stamp ≤ p.contact.year.last.stamp &&
    (p.contact.year.first.stamp ≤ r.entered.stamp ||
      p.priorPeriods.any (fun t => t.period.contains r.entered))) &&
    p.priorPeriods.all unused && p.firstYearException.isNone && !p.reorganizedSolelyToAvoidMinimum

def InitialRelief (p : MinimumYear) :=
  p.firstYearException = none ∧ ¬p.reorganizedSolelyToAvoidMinimum ∧
    (∀ t ∈ p.priorPeriods, EarlierDormant t) ∧
    ∃ r ∈ p.enrollments, 20000101 ≤ r.entered.stamp ∧ r.entered.stamp ≤ p.contact.year.last.stamp ∧
      (p.contact.year.first.stamp ≤ r.entered.stamp ∨
        ∃ t ∈ p.priorPeriods, t.period.contains r.entered)

theorem first_counted_year (p : MinimumYear) : newFiler p ↔ InitialRelief p := by
  simp [newFiler, InitialRelief, unused_first, and_assoc]
  grind

def postFinal (p : MinimumYear) :=
  p.previousFinalReturn.any fun f =>
    f.yearEnd.stamp < p.contact.year.first.stamp && EnterpriseLaw.canWaiveFollowing f == some true

def PostFinal (p : MinimumYear) :=
  ∃ f, p.previousFinalReturn = some f ∧ f.yearEnd.stamp < p.contact.year.first.stamp ∧
    EnterpriseLaw.goodFinal f ∧ EnterpriseLaw.SubsequentRelief f

theorem after_final (p : MinimumYear) : postFinal p ↔ PostFinal p := by
  simp [postFinal, PostFinal, any_witness, EnterpriseLaw.relief_after_final_year]

def waive (p : MinimumYear) :=
  shortDormant p.contact || p.creditUnion || p.cooperative.any cooperativeTerm || newFiler p ||
    (!p.operatedAfterOldFiling && p.oldDomestic1905bFiling.any (fun d => d.stamp ≤ p.contact.year.first.stamp)) ||
    postFinal p || p.armedForces.any smallDeployed

def Waiver (p : MinimumYear) :=
  Dormant p.contact ∨ p.creditUnion ∨
    (∃ c, p.cooperative = some c ∧ FiveYears c) ∨ InitialRelief p ∨
    (¬p.operatedAfterOldFiling ∧ ∃ d, p.oldDomestic1905bFiling = some d ∧ d.stamp ≤ p.contact.year.first.stamp) ∨
    PostFinal p ∨ ∃ m, p.armedForces = some m ∧ DeployedRelief m

theorem waiver_grounds (p : MinimumYear) : waive p ↔ Waiver p := by
  simp [waive, Waiver, no_business_for_fifteen_days, first_counted_year, after_final, any_witness,
    five_certified_years, deployed_owner, or_assoc]

def domestic (p : MinimumYear) :=
  p.enrollments.any (fun r => r.domestic && r.entered.stamp ≤ p.contact.year.last.stamp)

def lower (p : MinimumYear) :=
  domestic p && miner p.principalBusinessAtFormation

def Reduced (p : MinimumYear) :=
  (∃ r ∈ p.enrollments, r.domestic ∧ r.entered.stamp ≤ p.contact.year.last.stamp) ∧
    InactiveMiner p.principalBusinessAtFormation

theorem domestic_mining (p : MinimumYear) : lower p ↔ Reduced p := by
  simp [domestic, lower, Reduced, mining_status]

def floorDollars (p : MinimumYear) :=
  if !exposed p || waive p then 0 else if lower p then 25 else 800

def FloorDue (p : MinimumYear) (amount : Nat) :=
  (amount = 0 ∧ (Waiver p ∨ ¬Exposure p)) ∨
  (Exposure p ∧ ¬Waiver p ∧ ((Reduced p ∧ amount = 25) ∨ (¬Reduced p ∧ amount = 800)))

theorem annual_minimum (p : MinimumYear) (amount : Nat) :
    floorDollars p = amount ↔ FloorDue p amount := by
  unfold FloorDue floorDollars
  rw [← state_link, ← domestic_mining, ← waiver_grounds]
  grind

/-- §23153(h) constrains legislation concerning (d)(1) during the
    calendar year. It does not index the $25 (d)(2) minimum. -/
structure MinimumFinding where
  annualDollars : Nat
  ceilingOnD1DollarsThisCalendarYear : Nat
  ftbMayRegulateDeployedReliefAndDefineCessation : Bool
  deriving Repr, ToJson, DecidableEq

def minimumResult (p : MinimumYear) : MinimumFinding :=
  ⟨floorDollars p,800 + 800/10,CorpContact.mayDefineCessation 2025⟩

def CeilingAndAmount (p : MinimumYear) (v : MinimumFinding) :=
  FloorDue p v.annualDollars ∧ v.ceilingOnD1DollarsThisCalendarYear * 100 = 110 * 800 ∧
    v.ftbMayRegulateDeployedReliefAndDefineCessation

theorem this_year_limits (p : MinimumYear) (v : MinimumFinding) :
    minimumResult p = v ↔ CeilingAndAmount p v := by
  cases v
  simp [minimumResult, CeilingAndAmount, ← annual_minimum, CorpContact.mayDefineCessation]
  grind

def minimumTax (p : MinimumYear) : Outcome MinimumFinding :=
  requireFacts (annualRecords p) minimumGaps
    (assess (exposed p) (waive p || lower p) (minimumResult p))

def LawMinimum (p : MinimumYear) (y : Outcome MinimumFinding) :=
  Supported (annualRecords p) minimumGaps
    (Determination (Exposure p) (Waiver p ∨ Reduced p) (CeilingAndAmount p) y) y

theorem minimum_2025 (p : MinimumYear) (y : Outcome MinimumFinding) :
    minimumTax p = y ↔ LawMinimum p y := by
  have exc : (waive p || lower p) ↔ Waiver p ∨ Reduced p := by
    simp [waiver_grounds, domestic_mining]
  exact supported Iff.rfl (determines (state_link p) exc (this_year_limits p) y)

def januaryAfter (day : Nat) : MinimumYear :=
  let entered := Date.mk 2024 12 day
  ⟨.corporation,⟨calendar,⟨true,false,true,true,[]⟩,none,none,none⟩,
   [⟨true,entered,none,some calendar.first,none⟩],[⟨⟨entered,⟨2024,12,31⟩⟩,false⟩],
   false,none,none,false,.ordinary,none,false,none,none⟩

def minimumRule : Rule := rule LawMinimum minimumTax minimum_2025 (januaryAfter 17)

theorem dormant_period_preserves_relief :
    floorDollars (januaryAfter 17) = 0 ∧ floorDollars (januaryAfter 16) = 800 ∧
    floorDollars {januaryAfter 17 with firstYearException := some .qsub1361b3} = 800 := by decide +kernel

theorem fifth_taxable_year_sixth_and_service :
    cooperativeTerm ⟨true,2022,some 1,5⟩ ∧ ¬cooperativeTerm ⟨true,2022,some 1,6⟩ ∧
    smallDeployed ⟨1,true,true,true,false,false,25000000,-1,false⟩ ∧
    ¬smallDeployed ⟨1,true,true,true,false,false,25000001,-1,false⟩ := by decide +kernel

end TaxLaw.CheckCorporate
