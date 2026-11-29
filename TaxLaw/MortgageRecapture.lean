import TaxLaw.MunicipalFacilities
import TaxLaw.CompensationReturn
import TaxLaw.IntegrationChecks

namespace TaxLaw.Issue
open Lean SourceReading
open California (Date)

structure LoanProgram where
  veteran : Bool
  netProceeds : Nat
  qualifiedVeteranUse : Nat
  securedByState : Bool
  issuedByStateOrPoliticalSubdivision : Bool
  ordinaryProceedsUsedForOwnerOccupancy : Bool
  repaymentAndTimingRules : Bool
  additionalProgramTestsAfterCures : Bool
  privateBusinessTests : Bool

def mortgageClass (p : LoanProgram) : Alt.Purpose :=
  if !p.additionalProgramTestsAfterCures || p.privateBusinessTests then .unqualified
  else if p.veteran then
    if p.securedByState && percentAtLeast 95 p.qualifiedVeteranUse p.netProceeds
    then .veteranMortgage else .unqualified
  else if p.issuedByStateOrPoliticalSubdivision && p.ordinaryProceedsUsedForOwnerOccupancy &&
    p.repaymentAndTimingRules then .mortgage else .unqualified

def upYears (start stop : Date) := stop.year-start.year +
  if 100*start.month+start.day < 100*stop.month+stop.day then 1 else 0

def unadjusted (years : Nat) := 20*min years (10-years)

def holding (closing sold : Date) (paid : Option Date) :=
  let early := paid.filter (fun d => d.stamp < sold.stamp && upYears closing d ≤ 4)
  match early with
  | some d => 4*(upYears closing d)*(6 - upYears d sold)
  | none => unadjusted (upYears closing sold)

/-- IRC §143(m)(4)(E), nearest percentage point, half up. -/
def incomePct (magi limit : Nat) := min 100 ((magi-limit+25)/50)

structure Debt where
  testing : Date
  paidOff : Option Date
  highestBalance : Nat
  qualifiedBondOrCredit25Allowed : Bool
  taxpayerLiable : Bool
  solelyHomeImprovement : Bool
  /-- Form 8828 line 16 from lender for family size on sale date. -/
  qualifyingIndexed : Nat
  deriving Repr, ToJson, FromJson

structure Event where
  debt : Debt
  disposed : Date
  death : Bool
  timelyReplacementResidenceSameSiteAfterCasualty : Bool
  specialBasisGain : Nat
  modifiedIncome : Nat

def required (x : Event) :=
  x.debt.qualifiedBondOrCredit25Allowed && x.debt.taxpayerLiable && !x.debt.solelyHomeImprovement &&
  !x.death && !x.timelyReplacementResidenceSameSiteAfterCasualty &&
  x.disposed.stamp ≤ (ISO.afterMonths x.debt.testing 108).stamp

/-- Keep rational amounts through the half-gain limit and round
    the amount carried to Schedule 2. -/
def billed (x : Event) :=
  let loan := x.debt
  let product := loan.highestBalance*holding loan.testing x.disposed loan.paidOff*
    incomePct x.modifiedIncome loan.qualifyingIndexed
  if required x then (min product (80000*x.specialBasisGain)+80000)/160000 else 0

inductive MortgageQuestion where
  | bond (p : LoanProgram)
  | sale (x : Event)

def mortgageIssues : Article "US:143" := ⟨direct (fun _ => true)
  (fun m : MortgageQuestion => match m with
  | .bond p => Sum.inl (mortgageClass p)
  | .sale x => Sum.inr (billed x))⟩

theorem cap_sale (x : Event) : 2*billed x ≤ x.specialBasisGain+1 := by
  unfold billed; dsimp only; split <;> omega

theorem passing_by_death (x : Event) : billed {x with death := true} = 0 := by simp [billed,required]

theorem half_point (limit : Nat) : incomePct (limit+24) limit = 0 ∧
    incomePct (limit+25) limit = 1 := by unfold incomePct; omega

structure Transfer where
  income : Personal.Input
  residence : Home.Sale
  loan : Debt
  /-- Sole owner, original acquisition loan. No prior basis
      transfer under §§1033/1034, disposition other than ordinary
      sale, QSML, shared subsidy, or reissued certificates. -/
  isolatedSaleSameRecaptureBasisAndNotificationConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Consequence where
  sale : Home.Amounts
  recaptureMAGI : Nat
  percentIncome : Nat
  percentPeriod : Nat
  recapture8828 : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def homeSale (x : Transfer) : Except String Consequence := do
  let h := x.income.base.household
  let s := x.residence
  let l := x.loan
  if !x.isolatedSaleSameRecaptureBasisAndNotificationConfirmed || h.filing != .single ||
      x.income.child.isSome || l.testing != s.acquired || l.testing.year < 1991 ||
      l.highestBalance == 0 || !(ISO.afterMonths l.testing 108).valid ||
      l.paidOff.any (fun d => !d.valid || d.stamp ≤ l.testing.stamp || d.stamp > s.sold.stamp) then
    throw "Review Form 8828 testing date, special basis, subsidy, family size and debt"
  let (sale,r) ← Home.includeSale x.income s
  let ordinary ← Personal.calculate r
  let magi := (ordinary.federal.line.agi+h.taxExemptInterest-sale.federal.recognized).toNat
  let event : Event := ⟨l,s.sold,false,false,sale.federal.gain,magi⟩
  let due := billed event
  return ⟨sale,magi,incomePct magi l.qualifyingIndexed,holding l.testing s.sold l.paidOff,due,
    Remuneration.schedule2 ordinary due⟩

def sale (extra : Nat) (paid : Option Date := none) : Transfer :=
  let x : Date := ⟨2021,1,1⟩
  let p := Cases.principalDwelling
  let s := {p with acquired := x, grossProceeds := 410000, ownedInWindow := 54,
                   head := ⟨54,54,false,0,60,0,.none⟩,
                   periods := ⟨Home.ordinal p.sold-Home.ordinal x,0,0,0,0⟩}
  let r := Loss.simpleReturn {Loss.zero with wagesOneEarner := 120000} 0 0 0 0
  ⟨r,s,⟨x,paid,200000,true,true,false,120000-extra⟩,true⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem exclusion_and_recapture :
    (homeSale (sale 5000)).toOption.map (fun r => (r.sale.federal.recognized,r.recapture8828)) =
      some (0,12500) := by decide +kernel

end TaxLaw.Issue
