import TaxLaw.OneCreditForTwoTenants
import TaxLaw.IndexedPersonalUnits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw StateCreditLaw
open PersonalCredit (renterEligible)
open TaxCode.Individual (Filing)

-- Annual budget authority is a separate question from CPI indexing.
-- When the amount changes, keep the share exact in units of 1/24 dollar.
structure TenantBudget where
  household : TenantYear
  year : Nat
  dependents : Nat
  cpi : Option CPI
  expansion : Option Bool
  otherSeparateFiler : Option (Tenant × Int)
  sharedRental : Bool
  netTaxBeforeRent : Nat
  returnsClaiming : Nat
  totalClaimed : Nat
  deriving Repr, ToJson, FromJson

def tenantThreshold (x : TenantBudget) : Option Nat := do
  if x.year == 1998 then return 25000
  if x.year == 2025 then return 53994
  let i ← x.cpi
  guard (i.taxYear == x.year)
  let t ← adjustedTenantLimits i
  return t.1

def rentRate (x : TenantBudget) :=
  rentBudget ⟨x.year, x.household.filing != .single, x.dependents,x.expansion⟩

def tenantShares (x : TenantBudget) (limit : Nat) : Option Nat := do
  let h := x.household
  let m := h.tenant.occupancy.fullResidentMonths
  guard (m ≤ 12)
  if !(eligibleTenant h.tenant) || h.californiaAGIFromAllSources >
      (if California.narrow h.filing then limit else 2*limit : Nat) then return 0
  match h.electedShare with
  | .ordinary => return if h.filing == .mfs then m else m*2
  | .noClaim => return 0
  | .jointHalf =>
    guard (h.filing == .mfj)
    return m
  | .separateFull =>
    let (other,agi) ← x.otherSeparateFiler
    let pair := SpouseRent.mk h.tenant other x.sharedRental h.californiaAGIFromAllSources agi .first
    guard (h.filing == .mfs && consistentSpouses pair && x.sharedRental && m == 12 &&
      other.occupancy.fullResidentMonths == 12 && eligibleTenant other && agi ≤ limit)
    return 24

def rent24 (x : TenantBudget) : Option Nat := do
  let limit ← tenantThreshold x
  let (amount,_) ← rentRate x
  let units ← tenantShares x limit
  return min (24*x.netTaxBeforeRent) (units*amount)

theorem rent_never_creates_refund (x : TenantBudget) (credit : Nat)
    (h : rent24 x = some credit) : credit ≤ 24*x.netTaxBeforeRent := by
  unfold rent24 at h
  cases a : tenantThreshold x <;> simp [a] at h
  rename_i limit
  cases b : rentRate x with
  | none => simp [b] at h
  | some pair =>
    rcases pair with ⟨n,date⟩
    cases c : tenantShares x limit <;> simp [b,c] at h
    omega

def rentedRows (x : TenantBudget) : List EstimateLine :=
  let h := x.household
  let p := h.tenant.occupancy
  let t := tenantThreshold x
  let full := rentRate x
  let credit := rent24 x
  let year : Bool := x.year ≥ 1998
  let next : Bool := x.year ≥ 2026
  let expanded := next && x.expansion == some true
  let smaller := next && x.expansion == some false
  let low := t.getD 0
  let broad := !California.narrow h.filing
  let ceiling := if broad then 2*low else low
  let good := year && eligibleTenant h.tenant
  let ok := good && t.isSome && h.californiaAGIFromAllSources ≤ ceiling
  let rate := (full.getD (0,none)).1
  let separate := h.filing == .mfs
  let om := x.otherSeparateFiler.map (fun r => r.1.occupancy.fullResidentMonths)
  let both := separate && om.isSome
  let me := p.fullResidentMonths == 12
  let spouse := om == some 12
  let portion := fun (test : Bool) => [clause (year && test && credit.isSome) False
      (Effect.fractionalDollars (credit.getD 0) 24)]
  let fact := fun (test : Bool) => taxLine (year && test)
  let purpose := taxLine year
  let adjust : Bool := x.year ≥ 1999
  let cpi := if x.year == 2025 then some (CPI.mk 2025 52421 300)
               else x.cpi.filter (fun q => q.taxYear == x.year)
  let bp := (cpi.map (fun q => (10000 + q.juneToJuneChangeInBasisPoints).toNat)).getD 0
  [portion true ++ missingEstimate (year && credit.isNone) "Check CPI, annual budget, filing election and spouse",
   baseLine (ok && broad) ceiling,baseLine (ok && broad && !next) 120,
   taxUnless (ok && broad && next) smaller "Use expanded amount if authorized",
   baseLine (ok && broad && expanded && x.dependents == 0) 250,
   baseLine (ok && broad && expanded && x.dependents > 0) 500,
   baseLine (ok && !broad) ceiling,baseLine (ok && !broad && !next) 60,
   taxUnless (ok && !broad && next) smaller "Check budget",
   baseLine (ok && !broad && expanded && x.dependents == 0) 250,
   baseLine (ok && !broad && expanded && x.dependents > 0) 500,
   portion (separate || h.filing == .mfj),
   portion (both && me != spouse),portion (both && !me && !spouse),
   portion (both && me && spouse && p.separateResidencesAllYear),
   fact good "Qualified renter",
   fact (p.fullResidentMonths ≥ 6 && p.fullResidentMonths ≤ 12) "FTB six-month residency test",
   fact p.principalCAAtLeastHalfYear "At least half-year rental and occupancy as principal residence",
   fact (!renterEligible p) "Check disqualifying facts",
   taxUnless (year && p.exemptMoreThanHalfYear) p.possessoryTaxOrEquivalent "Exclude exempt premises",
   fact p.majorityWithPersonWhoClaimedTenant "Exclude claimed dependent",
   taxUnless (year && (p.ownHomeownerExemption || p.spouseHomeownerExemption))
     (!p.ownHomeownerExemption && p.separateResidencesAllYear) "Homeowner exclusion",
   portion (!me && ok),
   fact (h.electedShare != .noClaim) "Supply FTB information under penalty of perjury",
   fact (h.electedShare != .noClaim) "Use prescribed return",
   taxUnless year (!validPremises h.tenant.place) "Eligible premises, including qualifying mobilehome lot",
   fact true "Operative since 1998",taxLine adjust "Recompute AGI limits annually",
   quarterDate adjust ⟨x.year,8,1⟩,
   [clause (adjust && cpi.isSome && t.isSome) False (.rate bp 10000)],
   baseLine (adjust && t.isSome) low,baseLine (adjust && t.isSome) (2*low),
   baseLine smaller 0 ++ missingEstimate (next && x.expansion.isNone) "Check Budget Act appropriations",
   baseLine (ok && smaller) rate,
   purpose "Legislative findings under Section 41",purpose "Goals and measurements",
   purpose "Address housing affordability",purpose "Aid rent-burdened households",
   purpose "Recognize single-parent rental costs",purpose "Stimulate consumer spending",
   taxLine expanded "FTB written report",
   [clause expanded False (.count x.returnsClaiming)],
   [clause (expanded && x.returnsClaiming > 0) False (.fractionalDollars x.totalClaimed x.returnsClaiming)],
   quarterDate expanded ⟨x.year+2,7,1⟩ ++ taxLine expanded
     "To Senate Budget and Fiscal Review, Assembly Budget, both houses' Appropriations and Revenue and Taxation committees per Government Code 9795"]

def tenantProposal (authority : Option Bool) : TenantBudget :=
  ⟨⟨lease 9,.mfs,41000,.ordinary⟩,2026,1,some ⟨2026,53994,200⟩,
     authority,some (lease 12,50900),true,800,5,1400⟩

theorem renter_annual_authority :
    rent24 (tenantProposal none) = none ∧
    rent24 (tenantProposal (some false)) = some (24*45) ∧
    rent24 (tenantProposal (some true)) = some (24*187+12) ∧
    rent24 {(tenantProposal (some true)) with netTaxBeforeRent := 75} = some (24*75) ∧
    (adjustedTenantLimits ⟨2025,52421,300⟩).map Prod.fst = some 53994 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
