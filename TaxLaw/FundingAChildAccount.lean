import TaxLaw.FederalRateYears
import TaxLaw.TrusteesAndOversight
import TaxLaw.ReviewEmployerPlan

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw (ChildElection Contributor GrowthIRA Investment530 Limits530 YoungExit
  TrusteeReport)

structure ProgramDeposit where
  deposits : Redress.EmployerPlan
  otherCountedInAccount : Nat
  terms : JointCondition.Program
  deriving Repr,ToJson,FromJson

def excludedEmployer530 (x : ProgramDeposit) : Option (Nat × Nat) :=
  if x.terms.attributionPopulationAndAllDollarCountsConfirmed && ProtectedLaw.plan128 x.terms
  then ProtectedLaw.bothAccounts (x.deposits,x.otherCountedInAccount)
  else none

def accountProgram128 (x : ProgramDeposit) : List EstimateLine :=
  let r := excludedEmployer530 x
  let p := x.deposits
  let indexed := p.year≥2028 && p.indexingDenominator>0
  let cap := Redress.limit p
  let a := r.getD (0,0)
  [baseLine r.isSome a.1 ++ baseLine r.isSome a.2 ++
     missingEstimate r.isNone "Employee program, date, dollar caps and contribution acceptability",
   baseLine (Redress.sponsored p) cap,baseLine indexed (cap-2500),
   [clause indexed False (.fractionalDollars (2500*p.indexingNumerator) p.indexingDenominator)],
   numbers indexed 2026,baseLine indexed (cap-2500),
   taxLine (ProtectedLaw.plan128 x.terms && x.terms.attributionPopulationAndAllDollarCountsConfirmed)
      "Separate employee benefit program satisfying five incorporated tests"]

def employerCheck530 (low : Nat) : ProgramDeposit :=
  let q := ProtectedLaw.employerDeposit 4
  ⟨q.1,q.2,(ParentLaw.lowPaid low 0).plan⟩

def generalContribution (p : Contributor × Redress.General) : List EstimateLine :=
  let n := ProtectedLaw.proRataGeneral p
  [[clause n.isSome False (.fractionalDollars (n.getD 0) 100)],
   taxLine n.isSome "Qualified under section 530A(f)"]

-- A possession can elect to adopt the pilot. Its rule does not
-- turn a mirrored entitlement into a second federal payment.
structure PilotChoice where
  election : ChildElection
  possessionAdopted : Bool
  deriving Repr,ToJson,FromJson

def pilotPaid530 (q : PilotChoice) :=
  let p := q.election
  ProtectedLaw.pilot {p with underPossessionMirrorCode := p.underPossessionMirrorCode && !q.possessionAdopted}

def childPilot6434 (q : PilotChoice) : List EstimateLine :=
  let p := q.election
  let r := pilotPaid530 q
  let ok := r.isSome
  let due := baseLine ok 1000
  let issued := p.ssnIssued.valid && p.election.valid && p.ssnIssued.stamp<p.election.stamp
  [due,quarterDate ok (if p.election.stamp≥20260704 then p.election else ⟨2026,7,4⟩),
   taxLine p.citizenQualifyingChild152c "Qualifying child",
   quarterDate (p.dateBorn.valid && 2025≤p.dateBorn.year && p.dateBorn.year≤2028) p.dateBorn,
   taxLine (!p.anyPrior6434Election) "No prior election by anyone",
   taxLine p.citizenQualifyingChild152c "US citizen",quarterDate p.prescribedAndSSN24h7Included p.election,
   taxLine p.prescribedAndSSN24h7Included "Include child's qualifying SSN",quarterDate issued p.ssnIssued,
   due,taxLine ok "No 6402(c) through (f) offset or similar offset",
   taxLine ok "No offset for other assessed federal taxes",quarterDate ok ⟨2028,1,1⟩,
   taxUnless p.underPossessionMirrorCode (!q.possessionAdopted) "Mirrored entitlement",
   taxLine ok "Pay the child's own 530A account"]

structure AccountMovements where
  opening : GrowthIRA
  investment : Investment530
  day : California.Date
  cola : Nat × Nat
  qualifiedFunding : Nat
  pilotPayment : Nat
  excludedEmployee : Nat
  otherOrdinary : Nat
  fullIncomingRollovers : Nat
  priorExcess : Nat
  repaidByExtendedFilingDeadline : Nat
  distribution : YoungExit
  generalRequest : Contributor × Redress.General
  report : TrusteeReport
  establishedAdditionalTaxBaseCA : Option Nat
  deriving Repr,ToJson,FromJson

def accountAge (x : AccountMovements) :=
  x.opening.ageYearEnd + (x.day.year-x.opening.year)

def held530 (x : AccountMovements) :=
  ProtectedLaw.validOpening x.opening && x.day.valid && x.day.year≥x.opening.year

def growthYear (x : AccountMovements) := held530 x && accountAge x<18

def annualChildCap (x : AccountMovements) :=
  ProtectedLaw.accountLimit ⟨x.day.year,x.day,true,true,0,0,x.cola.1,x.cola.2⟩

-- Counts and basis exclusions are different aggregates. These are
-- classified cash receipts in dollars. The grant inquiry below uses cents.
def countMinors (x : AccountMovements) : Option Limits530 :=
  if growthYear x && x.day.stamp≥20260704 && (x.day.year<2028 || x.cola.2>0) then
    ProtectedLaw.overage ⟨x.day.year,x.opening.year+(18-x.opening.ageYearEnd),x.qualifiedFunding,
      x.pilotPayment,x.excludedEmployee,x.otherOrdinary,annualChildCap x,
      x.priorExcess,x.repaidByExtendedFilingDeadline⟩
  else none

def eventMinor (ca : Bool) (x : AccountMovements) : Option ProtectedLaw.Deemed :=
  if !held530 x then none
  else
    -- Paragraph (5) tests the age when the contribution was made.
    -- Its correction may be distributed in a later tax year.
    match x.distribution with
    | .excessContributedInGrowthPeriod p i =>
        if p == 0 then none else some (.excludedAndDistributeeAdditionalTax p (if ca then 0 else i))
    | kind => ProtectedLaw.transitions ca (x.day.year,accountAge x,kind)

theorem returned_growth_excess (ca : Bool) (x : AccountMovements) (p income : Nat)
    (held : held530 x) (correcting : x.distribution = .excessContributedInGrowthPeriod p income)
    (nonzero : p ≠ 0) :
    eventMinor ca x = some (.excludedAndDistributeeAdditionalTax p (if ca then 0 else income)) := by
  simp [eventMinor,held,correcting,nonzero]

def reporting530 (ca : Bool) (x : AccountMovements) :=
  if held530 x && x.report.year==x.day.year && x.report.ageAttainedDuringYear==accountAge x then
    ProtectedLaw.trusteeNotice ca x.report else none

theorem deposited_not_double_counted (x : AccountMovements) (v : Limits530)
    (h : countMinors x = some v) :
    v.countedUnderAnnualLimit = x.otherOrdinary+x.excludedEmployee ∧
    v.ignoredForContractBasis = x.qualifiedFunding+x.pilotPayment+x.excludedEmployee ∧
    v.under4973b = v.countedUnderAnnualLimit - annualChildCap x +
      x.priorExcess - x.repaidByExtendedFilingDeadline := by
  simp [countMinors,ProtectedLaw.overage] at h
  grind

def lateMinor (toABLE : Nat) : AccountMovements :=
  { opening := ⟨2026,17,true,true,true,false,true,false,true,true⟩
    investment := ⟨true,true,true,true,true,false,false,1000,true⟩
    day := ⟨2026,12,20⟩, cola := (0,1), qualifiedFunding := 25, pilotPayment := 0
    excludedEmployee := 2500, otherOrdinary := 2500, fullIncomingRollovers := 0
    priorExcess := 0, repaidByExtendedFilingDeadline := 0
    distribution := .trustee true true false true 5025 toABLE
    generalRequest := ProtectedLaw.district 5000
    report := ⟨2026,17,false,2500,none⟩, establishedAdditionalTaxBaseCA := none }

def excessDistribution : AccountMovements :=
  { (lateMinor 0) with
      otherOrdinary := 2700
      distribution := .excessContributedInGrowthPeriod 200 28
      repaidByExtendedFilingDeadline := 200 }

theorem young_investment_events :
    excludedEmployer530 (employerCheck530 2750) = some (600,0) ∧
    excludedEmployer530 (employerCheck530 2749) = none ∧
    (countMinors excessDistribution).map (·.under4973b) = some 0 ∧
    eventMinor false (lateMinor 5025) = some .rolloverExcluded ∧
    eventMinor true (lateMinor 5024) = some .noDistributionAllowed ∧
    eventMinor false excessDistribution = some (.excludedAndDistributeeAdditionalTax 200 28) ∧
    eventMinor true excessDistribution = some (.excludedAndDistributeeAdditionalTax 200 0) :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
