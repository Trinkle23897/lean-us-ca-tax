import TaxLaw.Deductible
import TaxLaw.Home

namespace TaxLaw.Taxable
open SourceReading California Lean
open TaxCode.Individual (Filing)

-- §2(a) for calendar years. Candidates and household tests are
-- supplied after §152 exceptions, including absences and adoption.
-- For a missing spouse use dates only when the missing status
-- continued to the date in question. The Vietnam exclusion affects
-- only the combat-termination branch.
structure Missing where
  determination37USC556or5USC5566 : Option Nat
  terminationUnder112 : Option Nat
  vietnam : Bool

def missingYear (x : Missing) :=
  let deadline := if x.vietnam then none else x.terminationUnder112.map (·+2)
  match x.determination37USC556or5USC5566,deadline with
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

structure Widow where
  deathOrMissing : Sum Nat Missing
  remarriedSince : Bool
  joint6013AvailableDisregardingA3 : Bool
  home : Kin.Cost
  sonDaughterOrStepWholeYearDependentIgnoring152b1b2d1BAnd151 : Bool

def survivor (q : Widow) :=
  let y := Sum.elim some missingYear q.deathOrMissing
  !q.remarriedSince && y.any (fun year =>
    Kin.qualifiesSurvivor (.widowedNotRemarried year q.joint6013AvailableDisregardingA3)
      q.home q.sonDaughterOrStepWholeYearDependentIgnoring152b1b2d1BAnd151)

def stateSurviving : Article "CA:17046" := ⟨direct (fun _ => true) survivor⟩

theorem combat_dates :
    missingYear ⟨some 2025,some 2022,false⟩ = some 2024 ∧
    missingYear ⟨some 2025,some 2022,true⟩ = some 2025 ∧
    missingYear ⟨none,none,false⟩ = none := by decide +kernel

structure HeadCandidate where
  homePaid : Kin.Cost
  togetherOverHalfYear : Bool
  ownParentWholeYearHome : Bool
  qualifiedChildDisregard152e : Bool
  marriedAndExcludedBy152b2Or3 : Bool
  otherDependentWith151 : Bool
  onlyDependentBy152d2HorMultipleSupport : Bool

def supportsHead (p : HeadCandidate) :=
  Kin.maintains p.homePaid && !p.onlyDependentBy152d2HorMultipleSupport &&
   ((p.togetherOverHalfYear && ((p.qualifiedChildDisregard152e && !p.marriedAndExcludedBy152b2Or3) ||
      p.otherDependentWith151)) || (p.ownParentWholeYearHome && p.otherDependentWith151))

structure Filer where
  marriage : Definitions.Status
  widow : Option Widow
  spouseNonresidentAlienDuringYear : Bool
  filerNonresidentAlienDuringYear : Bool
  candidates : List HeadCandidate

structure FilerTests where
  surviving : Bool
  householdHead : Bool
  unmarriedForPartI : Bool
  alienNeeds871or877For1and55 : Bool

def tests (p : Filer) : FilerTests :=
  let alone := !Definitions.marriedA p.marriage || Definitions.apartB p.marriage
  let q := p.widow.any survivor
  ⟨q,!p.filerNonresidentAlienDuringYear && (alone || p.spouseNonresidentAlienDuringYear) &&
    !q && p.candidates.any supportsHead,alone,p.filerNonresidentAlienDuringYear⟩

def statuses : Article "US:2" := ⟨direct (fun _ => true) (fun x => (tests x,"Taxable income under §63"))⟩

theorem exclusive (q : Filer) (w : (tests q).surviving) : (tests q).householdHead = false := by
  change q.widow.any survivor = true at w
  simp [tests,w]

-- §1(h)(11) and the §246(c) holding test, for a continuous lot.
-- Each excluded date is an independently determined risk-reduction
-- day. The acquisition day is excluded, the disposition day counted.
structure Holding where
  bought : Date
  exDividend : Date
  soldOrHeldThrough : Date
  preferredPeriodDays : Option Nat
  riskReduced : List Date
  deriving Repr, ToJson, FromJson

def radius (p : Holding) := if p.preferredPeriodDays.any (· > 366) then 90 else 60

def overlap (p : Holding) : Nat × Nat :=
  let center := Home.ordinal p.exDividend
  (max (Home.ordinal p.bought+1) (center-radius p),
    min (Home.ordinal p.soldOrHeldThrough) (center+radius p))

def counted (p : Holding) :=
  let (a,b) := overlap p
  let omitDays := p.riskReduced.filter (fun day => a ≤ Home.ordinal day && Home.ordinal day ≤ b)
  b+1-a-omitDays.length

structure Issuer where
  domesticOrTreated7874b : Bool
  usPossessionOrEligibleSatisfactoryTreatyWithInformationExchange : Bool
  readilyTradableOnUSMarket : Bool
  pficThisOrPreviousYear : Bool
  surrogateAfterStatutoryDate : Bool
  exempt501or521ThisOrPreviousYear : Bool
  deriving Repr, ToJson, FromJson

def eligibleCompany (co : Issuer) :=
  !co.exempt501or521ThisOrPreviousYear && (co.domesticOrTreated7874b ||
    ((co.usPossessionOrEligibleSatisfactoryTreatyWithInformationExchange || co.readilyTradableOnUSMarket) &&
      !co.pficThisOrPreviousYear && !co.surrogateAfterStatutoryDate))

-- One homogeneous tranche with separately established §§854/857
-- limit, §163(d)(4) election and exclusion of related payments.
structure Dividend where
  company : Issuer
  holding : Holding
  amount : Nat
  eligibleAfter854and857 : Nat
  relatedPaymentObligationOr591or404k : Bool
  takenAsInvestmentIncome : Nat
  deriving Repr, ToJson, FromJson

def qualifies (p : Dividend) :=
  eligibleCompany p.company && !p.relatedPaymentObligationOr591or404k &&
    counted p.holding > radius p.holding

def preferential (p : Dividend) :=
  if qualifies p then (min p.amount p.eligibleAfter854and857)-p.takenAsInvestmentIncome else 0

def longLoss (loss aggregateQualifiedExtraordinary1059c : Nat) :=
  min loss aggregateQualifiedExtraordinary1059c

theorem dividend_limit (p : Dividend) :
    preferential p ≤ p.amount ∧ preferential p ≤ p.eligibleAfter854and857 ∧
    (counted p.holding ≤ radius p.holding → preferential p = 0) := by
  unfold preferential qualifies
  split <;> simp_all <;> omega

theorem foreign_exception (c : Issuer) (a : c.pficThisOrPreviousYear)
    (f : c.domesticOrTreated7874b = false) : eligibleCompany c = false := by
  simp [eligibleCompany,a,f]

structure DividendInput where
  taxpayer : Personal.Input
  item : Dividend
  receiptIn2025AndOrdinaryTaxabilityBothConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure DividendResult where
  thresholdDays : Nat
  countedDays : Nat
  qualifiedDividend : Nat
  ordinaryOnly : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def dividendReturn (s : DividendInput) : Except String DividendResult := do
  let d := s.item
  let p := d.holding
  if !s.receiptIn2025AndOrdinaryTaxabilityBothConfirmed ||
    !p.bought.valid || !p.exDividend.valid2025 || !p.soldOrHeldThrough.valid ||
    p.exDividend.stamp ≤ p.bought.stamp || p.soldOrHeldThrough.stamp < p.exDividend.stamp ||
    (p.riskReduced.map Date.stamp).eraseDups.length != p.riskReduced.length ||
    !p.riskReduced.all Date.valid ||
    d.eligibleAfter854and857 > d.amount || d.takenAsInvestmentIncome != 0 then
    throw "Check ownership, ex date, unique risk dates, fund allocations, and any investment-interest election"
  let x := s.taxpayer
  let h := x.base.household
  if h.ordinaryDividends != 0 || h.qualifiedDividends != 0 || x.base.california.residence.source?.isSome ||
    x.investment.isSome || x.child.isSome || Personal.has2555 x then
    throw "Review existing dividends, nonresident sourcing, NIIT or child rates"
  let q := preferential d
  let h' := {h with ordinaryDividends := d.amount, qualifiedDividends := q}
  let result ← Personal.calculate {x with base := {x.base with household := h'}}
  return ⟨radius p,counted p,q,d.amount-q,result⟩

def exampleLot (oneMoreDay : Bool) : DividendInput :=
  let sale := if oneMoreDay then Date.mk 2025 7 1 else Date.mk 2025 6 30
  let days : Holding := ⟨⟨2025,5,1⟩,⟨2025,6,2⟩,sale,none,[]⟩
  ⟨Cases.baseline,⟨⟨true,false,false,false,false,false⟩,days,10000,10000,false,0⟩,true⟩

theorem one_day :
    preferential (exampleLot false).item = 0 ∧ preferential (exampleLot true).item = 10000 ∧
    (let d := (exampleLot true).item
     preferential {d with holding := {d.holding with riskReduced := [⟨2025,5,20⟩]}} = 0) :=
  by decide +kernel

end TaxLaw.Taxable
