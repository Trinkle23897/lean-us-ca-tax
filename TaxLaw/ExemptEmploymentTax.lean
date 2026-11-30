import TaxLaw.ExemptEventClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive ATEOClass where
  | exempt501 | cooperative521 | income115 | political527 | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AffiliationRule where
  | own | controlling | controlled | commonControl | supported | supporting | vebaSponsor | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

structure PayByEmployer where
  relation : AffiliationRule
  organization : ATEOClass
  vested3401Including457f : Nat
  rothOrMedical : Nat := 0
  disallowed162m : Nat := 0
  /-- Current separations, disjoint from wages above, all counted when
      vested. Qualified retirement and medical payments tracked separately. -/
  separationCash : Nat := 0
  separationPresentValue : Nat := 0
  exemptQualifiedPlan : Nat := 0
  exempt403bOr457b : Nat := 0
  exemptMedicalSeparation : Nat := 0
  deriving Repr, ToJson, FromJson

def PayByEmployer.ordinary (p : PayByEmployer) :=
  p.vested3401Including457f-p.rothOrMedical-p.disallowed162m

/-- A single employee of one focal ATEO and its related payors.
    P.L. 119-21 §70416 changes §4960(c)(2) for years beginning after
    2025-12-31. See 26 USC 4960(c)(2) (2024) and 26 CFR 53.4960-4. -/
structure ExecutivePayment where
  yearBegins : Nat
  employedAfter2016IncludingPredecessor : Bool
  topFiveIn2025 : Bool
  earlierCovered : Bool
  separationContingentAndHCE : Bool
  baseAmount : Nat
  singleCurrentSeparationEventAndNoOtherATEOAllocation : Bool
  payors : List PayByEmployer
  inspectPayor : Nat := 0
  deriving Repr, ToJson, FromJson

structure PayorBill where
  wagesForAllocation : Nat
  excessSeparated : Nat
  allocatedRemunerationTaxCents : Nat
  separationTaxCents : Nat
  deriving Repr, DecidableEq, ToJson

structure ExecutiveCharge where
  covered : Bool
  wages : Nat
  separationPV : Nat
  excessWageTaxCents : Nat
  separationTaxCents : Nat
  byPayor : List PayorBill
  deriving Repr, DecidableEq, ToJson

def allotFrom (running piece total original : Nat) :=
  DRD.ratio (running+piece) total original - DRD.ratio running total original

def executiveCharge (x : ExecutivePayment) : Option ExecutiveCharge := do
  let own := x.payors.filter (fun y => y.relation==.own)
  guard (x.singleCurrentSeparationEventAndNoOtherATEOAllocation && own.length==1 &&
    (x.yearBegins==2025 || x.yearBegins==2026) && x.payors.all (fun p =>
      p.rothOrMedical+p.disallowed162m≤p.vested3401Including457f && p.separationPresentValue≤p.separationCash))
  let ateo := own.any (fun y => y.organization != .other)
  let person := {CharityDuty.leaving 0 with
    applicableOrganizationEmployeeAfter2016 := ateo && x.employedAfter2016IncludingPredecessor,
    oneOfFiveHighestIn2025 := x.topFiveIn2025,coveredEarlierIncludingPredecessor := x.earlierCovered}
  let covered := CharityDuty.employee (x.yearBegins>2025) person
  let related := x.payors.filter (fun p => p.relation != .unrelated)
  let pv := (related.map (·.separationPresentValue)).sum
  let triggered := covered && x.separationContingentAndHCE && pv>0 && pv≥3*x.baseAmount
  let mut running := 0
  let mut figures := []
  for p in x.payors do
    let included := p.relation != .unrelated
    let share := if triggered && included then allotFrom running p.separationPresentValue pv x.baseAmount else 0
    let parachute := if triggered && included then p.separationCash-share else 0
    if included then running := running+p.separationPresentValue
    let earned := if included then p.ordinary+p.separationCash-parachute else 0
    let tax := if p.organization==.other then 0 else 21*parachute
    figures := PayorBill.mk earned parachute 0 tax :: figures
  let wages := (figures.map (·.wagesForAllocation)).sum
  let tax := if covered then 21*(wages-1000000) else 0
  let mut wagesAllocated := 0
  let mut results := []
  for b in figures.reverse do
    let charge := if wages==0 then 0 else allotFrom wagesAllocated b.wagesForAllocation wages tax
    results := {b with allocatedRemunerationTaxCents := charge}::results
    wagesAllocated := wagesAllocated+b.wagesForAllocation
  return ⟨covered,wages,pv,tax,(figures.map (·.separationTaxCents)).sum,results.reverse⟩

def executiveRows (x : ExecutivePayment) : TradeRows :=
  let t := executiveCharge x
  let s := t.bind (fun c => c.byPayor[x.inspectPayor]?)
  let p := x.payors[x.inspectPayor]?.getD {relation := .unrelated,organization := .other,vested3401Including457f := 0}
  let yes := t.any (·.covered)
  let amount := fun (g : ExecutiveCharge → Nat) => ratioIf yes ((t.map g).getD 0 : Nat) 100
  let wage := valueIf yes ((t.map (·.wages)).getD 0 : Nat)
  let payer := traceIf (yes && p.organization != .other) "Applicable exempt organization"
  let org := fun cls => traceIf (yes && p.organization==cls) "Applicable employer category"
  let kind := fun k => valueIf (yes && p.relation==k) p.ordinary
  let share := valueIf s.isSome ((s.map (·.wagesForAllocation)).getD 0 : Nat)
  let pv := valueIf yes ((t.map (·.separationPV)).getD 0 : Nat)
  let excess := valueIf yes ((s.map (·.excessSeparated)).getD 0 : Nat)
  [[amount (fun v => v.excessWageTaxCents+v.separationTaxCents)],[amount (·.excessWageTaxCents)],
   [amount (·.separationTaxCents)],[valueIf yes p.vested3401Including457f],
   [ratioIf yes ((s.map (fun u => u.allocatedRemunerationTaxCents+u.separationTaxCents)).getD 0 : Nat) 100],
   [payer],[payer],[org .exempt501],[org .cooperative521],[org .income115],[org .political527],
   [traceIf (yes && x.yearBegins==2025) "Top five or previously covered",
    traceIf (yes && x.yearBegins==2026) "Expanded employee rule"],[wage],[share],[valueIf yes p.rothOrMedical],
   [wage],[share],[kind .controlling,kind .controlled],[kind .commonControl],[kind .supported],
   [kind .supporting],[kind .vebaSponsor],
   [ratioIf yes ((s.map (·.allocatedRemunerationTaxCents)).getD 0 : Nat) 100],[share],[wage],
   [excess],[excess],[pv],[valueIf x.separationContingentAndHCE p.separationCash],
   [pv,valueIf yes (3*x.baseAmount)],[excess],[valueIf yes p.exemptQualifiedPlan],
   [valueIf yes p.exempt403bOr457b],[valueIf yes p.exemptMedicalSeparation],
   [valueIf (!x.separationContingentAndHCE) 0],[valueIf yes x.baseAmount],[pv],[valueIf yes p.disallowed162m],
   [checkIf yes "Related and multiple ATEO allocations under regulations"]]

def coveredRollover (year : Nat) : ExecutivePayment :=
  let own : PayByEmployer := {
    relation := .own,organization := .exempt501,vested3401Including457f := 800000,
    separationCash := 300000,separationPresentValue := 300000}
  let related := {own with relation := .controlled,organization := .other}
  ⟨year,true,false,false,true,200000,true,[own,related],0⟩

theorem top_five_expires_after_2025 :
    (executiveCharge (coveredRollover 2025)).map (·.excessWageTaxCents) = some 0 ∧
    (executiveCharge (coveredRollover 2026)).map (fun b =>
      (b.wages,b.separationTaxCents,b.excessWageTaxCents)) = some (1800000,4200000,16800000) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
