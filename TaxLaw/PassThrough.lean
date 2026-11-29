import TaxLaw.Income
import TaxLaw.Company

namespace TaxLaw.PassThrough
open California.Enterprise Lean
/-! Calendar year 2025. The entity election test is separate from the
    personal return of one owner. No 2026 late prepayment relief here. -/

inductive Entity where | partnership | sCorp | other
  deriving DecidableEq, Repr, FromJson, ToJson
inductive Owner where
  | individual | fiduciary | individualThroughSMLLC | corporation | partnership | disallowed
  deriving DecidableEq, Repr, FromJson, ToJson

structure Share where
  kind : Owner
  consent : Bool
  californiaDistributiveNet : Int
  guaranteedIncluded : Nat
  deriving Repr, FromJson, ToJson

def eligibleShare (m : Share) :=
  m.consent && (m.kind == .individual || m.kind == .fiduciary || m.kind == .individualThroughSMLLC)

def consentingAmount (m : Share) :=
  if eligibleShare m then (m.californiaDistributiveNet + m.guaranteedIncluded).toNat else 0

theorem nonconsent (p : Share) (n : p.consent = false) : consentingAmount p = 0 := by
  simp [consentingAmount, eligibleShare, n]

theorem partnership_member (p : Share) (n : p.kind = .partnership) :
    consentingAmount p = 0 := by simp [consentingAmount, eligibleShare, n]

theorem negative_member (p : Share) (loss : p.californiaDistributiveNet + p.guaranteedIncluded ≤ 0) :
    consentingAmount p = 0 := by unfold consentingAmount; split <;> omega

structure EntityElection where
  kind : Entity
  doingBusiness : Bool
  returnRequired : Bool
  publiclyTraded : Bool
  permittedOrRequiredCombinedGroup : Bool
  members : List Share
  timelyOriginalElection : Bool
  previousTax : Nat
  firstPaidByApplicableJuneDeadline : Nat
  deriving Repr, ToJson, FromJson

def entityEligible (e : EntityElection) :=
  e.kind != .other && e.doingBusiness && e.returnRequired && !e.publiclyTraded &&
    !e.permittedOrRequiredCombinedGroup && !e.members.isEmpty &&
    e.members.all (fun m => m.kind != .disallowed) &&
    (e.kind != .sCorp || e.members.all (fun m => m.guaranteedIncluded == 0 &&
      m.kind != .partnership && m.kind != .corporation))

def elective (e : EntityElection) : Option Int :=
  pte2025 (entityEligible e && e.timelyOriginalElection)
    (e.members.map consentingAmount).sum e.previousTax e.firstPaidByApplicableJuneDeadline

theorem conditions (e : EntityElection) :
    (elective e).isSome = true ↔ entityEligible e = true ∧ e.timelyOriginalElection = true ∧
      1000 ≤ e.firstPaidByApplicableJuneDeadline ∧
      e.previousTax ≤ 2*e.firstPaidByApplicableJuneDeadline := by
  unfold elective pte2025; split <;> simp_all [and_assoc] <;> grind

def carryValid (origin current : Nat) := origin ≤ current && current ≤ origin + 5

theorem expires (year : Nat) :
    carryValid year (year+5) = true ∧ carryValid year (year+6) = false := by
  simp [carryValid]

/-- §§1366(d),1367,1368(b). No accumulated E&P, no special ordering
    election, one class of stock. Basis starts after income increases.
    Deductions allowed here are BEFORE the §§465,469,461(l) limitations. -/
structure BasisChange where
  capitalGain : Nat
  deductibleByBasis : Nat
  suspended : Nat
  endingStock : Nat
  endingDebt : Nat
  deriving Repr, ToJson

def basis (stock debt distribution nondeductible loss : Nat) : BasisChange :=
  let remaining := stock - distribution
  let debtLeft := debt - (nondeductible - remaining)
  let shares := remaining - nondeductible
  let useStock := min shares loss
  let useDebt := min debtLeft (loss-useStock)
  ⟨distribution-stock,useStock+useDebt,loss-useStock-useDebt,shares-useStock,debtLeft-useDebt⟩

theorem distribution_excess (stock debt distribution cost loss : Nat) :
    let p := basis stock debt distribution cost loss
    (p.capitalGain > 0 ↔ stock < distribution) ∧
      p.deductibleByBasis ≤ stock + debt ∧ p.suspended + p.deductibleByBasis = loss := by
  simp only [basis]; omega

structure SoleBusiness where
  /-- One resident individual, domestic eligible corporation, one class.
      Shareholder wages are already included in payroll and expenses. -/
  validSElection : Bool
  activeDomesticEligibleOneOwnerOneClass : Bool
  corporateActivity : Corp.Activities
  profitBeforeEntityStateTaxes : Nat
  memberElects : Bool
  permittedOrRequiredCombined : Bool
  timelyOriginalReturnElection : Bool
  priorPte : Nat
  timelyJunePayment : Nat
  /-- Cash-basis expenses actually paid and deductible in 2025. -/
  deductibleFranchiseTaxPaid : Nat
  deductiblePtePaid : Nat
  includesAllGrossReceipts : Nat
  wageLimitationBasis : Nat
  qualifiedPropertyBasis : Nat
  specifiedService : Bool
  deriving Repr, ToJson, FromJson

structure Inclusion where
  franchise : Nat
  electiveTax : Nat
  californiaOwnerCredit : Nat
  federalOrdinaryAndQBI : Nat
  stateOrdinary : Nat
  deriving ToJson, Repr

def ownerIncome (profit franchiseDue pteDue franchisePaid ptePaid : Nat) : Inclusion :=
  ⟨franchiseDue,pteDue,pteDue,profit-franchisePaid-ptePaid,profit⟩

theorem business_deduction (p f e fp ep : Nat) (h : fp + ep ≤ p) :
    let r := ownerIncome p f e fp ep
    r.federalOrdinaryAndQBI + fp + ep = r.stateOrdinary ∧ r.californiaOwnerCredit = e := by
  simp [ownerIncome]; omega

def franchised (b : SoleBusiness) := (sCorporate {
  financial := false, status := Corp.status b.corporateActivity true,
  incomeBeforeSpecialDeduction := b.profitBeforeEntityStateTaxes}).toNat

def requestElection (b : SoleBusiness) : EntityElection :=
  ⟨.sCorp,true,true,false,false,[⟨.individual,true,b.profitBeforeEntityStateTaxes,0⟩],
    b.timelyOriginalReturnElection,b.priorPte,b.timelyJunePayment⟩

def electedTax (b : SoleBusiness) : Option Nat :=
  if b.memberElects then (elective (requestElection b)).map Int.toNat else some 0

def postBusiness (x : Personal.Input) (b : SoleBusiness) (entityTax pte : Nat) : Inclusion × Personal.Input :=
  let r := x.base
  let c := r.california
  let h := r.household
  let profit := b.profitBeforeEntityStateTaxes
  let payments := b.deductibleFranchiseTaxPaid+b.deductiblePtePaid
  let amounts := ownerIncome profit entityTax pte b.deductibleFranchiseTaxPaid b.deductiblePtePaid
  let value := amounts.federalOrdinaryAndQBI
  let hh := {h with otherIncome := h.otherIncome + value, qbi := value}
  let cc := {c with
    adjustments := {c.adjustments with otherAdditions := c.adjustments.otherAdditions + payments},
    preferences := {c.preferences with business := some ⟨b.includesAllGrossReceipts,profit,0⟩},
    claims := {c.claims with pte := amounts.californiaOwnerCredit} }
  let choices := {x.elections with
    qbiWages := b.wageLimitationBasis, qbiUnadjustedPropertyBasis := b.qualifiedPropertyBasis,
    specifiedServiceBusiness := b.specifiedService }
  (amounts, {x with base := {r with household := hh, california := cc}, elections := choices})

/-- Ordinary, wholly CA, active S corporation that pays its entire elected
    PTE tax by the original due date, with one shareholder. No special
    federal/CA corporate taxes, distributions, suspended losses, debt basis
    restoration or payroll computations. No old credits in this example. -/
def includeBusiness (x : Personal.Input) (b : SoleBusiness) : Except String (Inclusion × Personal.Input) := do
  let r := x.base
  let c := r.california
  let h := r.household
  let a := b.corporateActivity
  if c.residence.source?.isSome || c.preferences.business.isSome || c.claims.pte > 0 ||
      h.seIncome ≠ 0 || h.qbi ≠ 0 || Personal.has2555 x || x.child.isSome then
    throw "Requires separate resident active-business case, without other QBI or PTE carryovers"
  let profit := b.profitBeforeEntityStateTaxes
  if !b.validSElection || !b.activeDomesticEligibleOneOwnerOneClass ||
      Corp.nexus a != some true || a.sales.here != a.sales.total ||
      a.daysInYear > 365 || a.daysInYear = 0 || a.noBusinessDuringShortYear ||
      b.includesAllGrossReceipts < profit || b.permittedOrRequiredCombined then
    throw "Review S election, ownership, CA apportionment or combined reporting"
  let entityTax := franchised b
  let some pte := electedTax b | throw "2025 PTE election unavailable"
  let payments := b.deductibleFranchiseTaxPaid + b.deductiblePtePaid
  if payments > profit || b.deductibleFranchiseTaxPaid > entityTax || b.deductiblePtePaid > pte ||
      (b.memberElects && min pte b.timelyJunePayment > b.deductiblePtePaid) then
    throw "Review payments, federal timing or negative K-1 outside this scenario"
  return postBusiness x b entityTax pte
end TaxLaw.PassThrough
