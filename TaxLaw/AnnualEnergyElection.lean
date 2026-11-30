import TaxLaw.ProjectCreditTerms
import TaxLaw.EnergyTransfer

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open SpecialExcise (Energy Credit)

inductive EnergyOwner where
  | exempt | stateOrSubdivision | valleyAuthority | tribal | alaskaNative | ruralElectric
  | taxablePerson | partnership | sCorporation | electingPartnerForEntityProperty
  deriving DecidableEq, Repr, ToJson, FromJson

def listedOwner : EnergyOwner → Bool
  | .exempt | .stateOrSubdivision | .valleyAuthority | .tribal | .alaskaNative | .ruralElectric => true
  | _ => false

def ownerAtEntityLevel (x : EnergyOwner) := x == .partnership || x == .sCorporation
def investmentRelated (c : Credit) :=
  [Credit.station30CBusiness,.commercial45Wd3,.energy,.advancedProject,.cleanInvestment].contains c
def energyITC (c : Credit) :=
  [Credit.energy,.advancedProject,.cleanInvestment].contains c
def productionTerm : Credit → Nat
  | .renewable | .cleanProduction | .hydrogen => 10
  | .sequestration => 12
  | _ => 0

def netElection (gross other capacity : Nat) := min gross (gross+other-capacity)

theorem payment_and_absorption_reconcile (gross other capacity : Nat) :
    let paid := netElection gross other capacity
    paid + min gross (capacity-other) = gross ∧
    min capacity (gross+other-paid) = min capacity (gross+other) := by
  unfold netElection
  omega

-- 26 CFR §1.6417-2(c)(3). General-purpose funds are excluded.
structure RestrictedGrant where
  fullCost : Nat
  taxExemptRestrictedAmount : Nat
  preLimitCredit : Nat
  deriving Repr, ToJson, FromJson
def creditNetOfGrant (g : RestrictedGrant) :=
  min g.preLimitCredit (g.fullCost-g.taxExemptRestrictedAmount)

theorem no_excess_grant_benefit (g : RestrictedGrant) :
    creditNetOfGrant g + min g.fullCost g.taxExemptRestrictedAmount ≤ g.fullCost := by
  unfold creditNetOfGrant
  omega

structure EnergyRegistration where
  yearEnds : Date
  submitted : Date
  unextendedDue : Date
  electionDeadline : Date
  governmentWithoutOrdinaryReturn : Bool
  validPropertyYearNumber : Bool
  originalOrPermittedCorrection : Bool
  deriving Repr, ToJson, FromJson

def deemedPaidDay (q : EnergyRegistration) :=
  if q.submitted.stamp < q.unextendedDue.stamp then q.unextendedDue else q.submitted

def registrationKnown (p : EnergyRegistration) (x : Energy) :=
  p.yearEnds.valid && p.submitted.valid && p.unextendedDue.valid && p.electionDeadline.valid &&
    x.starts.stamp ≤ p.yearEnds.stamp && x.firstInServiceOrBiofuelSaleUse.stamp ≤ p.yearEnds.stamp &&
    p.yearEnds.stamp ≤ p.submitted.stamp && p.yearEnds.stamp ≤ p.unextendedDue.stamp &&
    (p.governmentWithoutOrdinaryReturn || p.unextendedDue.stamp ≤ p.electionDeadline.stamp)

structure TermElection where
  firstYear : Nat
  firstRequiredElectionValid : Bool
  irrevocablyRevokedBeginning : Option Nat
  deriving Repr, ToJson, FromJson

structure TransferPayment where
  cash : Nat
  precedingBuyerYearEnd : Date
  firstBuyerYearEnd : Date
  sellerRecoveryNotice : Bool
  buyerNotifiedRecapture : Bool
  recoveryEvent : Bool
  deriving Repr, ToJson, FromJson

/-- Regular calendar or fiscal years. The original service tax-year
    and initial timely election are separately established when the
    accounting period changed or predates 2023. -/
structure AnnualEnergyContract where
  details : Energy
  owner : EnergyOwner
  originalServiceTaxYear : Nat
  filing : EnergyRegistration
  electionTerm : Option TermElection
  grant : Option RestrictedGrant
  transfer : Option TransferPayment
  mirrorJurisdictionClaim : Bool
  deriving Repr, ToJson, FromJson

def ordinaryElectingKind (c : Credit) :=
  [Credit.sequestration,.hydrogen,.manufacturing].contains c

def validTerm (x : AnnualEnergyContract) (t : TermElection) :=
  let p := x.details
  let electing := !listedOwner x.owner
  let fixedStart := productionTerm p.credit > 0
  let first := if p.credit == .hydrogen then max 2023 x.originalServiceTaxYear
    else x.originalServiceTaxYear
  (listedOwner x.owner || ordinaryElectingKind p.credit) && t.firstRequiredElectionValid &&
    2023 ≤ t.firstYear && t.firstYear ≤ p.starts.year &&
    (!fixedStart || t.firstYear == first) &&
    t.irrevocablyRevokedBeginning.toList.all (fun y =>
      electing && t.firstYear < y && y ≤ min 2032 (t.firstYear+4))

def inProductionTerm (x : AnnualEnergyContract) :=
  let p := x.details
  let years := productionTerm p.credit
  let start := p.firstInServiceOrBiofuelSaleUse
  let endBefore := ISO.afterMonths start (12*years)
  years == 0 || (endBefore.valid && start.stamp ≤ x.filing.yearEnds.stamp && p.starts.stamp < endBefore.stamp)

def electionLive (x : AnnualEnergyContract) :=
  let p := x.details
  x.electionTerm.any fun t =>
    validTerm x t && !t.irrevocablyRevokedBeginning.any (· ≤ p.starts.year) &&
    if !listedOwner x.owner then
      p.starts.year < t.firstYear+5 && (t.firstYear == p.starts.year || x.filing.yearEnds.year ≤ 2032)
    else if productionTerm p.credit > 0 then inProductionTerm x
    else t.firstYear == p.starts.year

def buyerPeriod (q : EnergyRegistration) (t : TransferPayment) :=
  t.precedingBuyerYearEnd.valid && t.firstBuyerYearEnd.valid &&
    t.precedingBuyerYearEnd.stamp < q.yearEnds.stamp && q.yearEnds.stamp ≤ t.firstBuyerYearEnd.stamp

def participationKnown (x : AnnualEnergyContract) :=
  let p := x.details
  let direct := p.election == .directPay
  let live := electionLive x
  let listed := listedOwner x.owner
  registrationKnown x.filing p && listed == p.entity6417d1A &&
    (live && !listed) == p.electingTaxpayerApprovedYears6417d &&
    x.electionTerm.toList.all (validTerm x) &&
    (productionTerm p.credit == 0 || (x.originalServiceTaxYear ≤ p.firstInServiceOrBiofuelSaleUse.year &&
      p.firstInServiceOrBiofuelSaleUse.year ≤ x.originalServiceTaxYear+1)) &&
    x.grant.toList.all (fun g => direct && listed && investmentRelated p.credit &&
      creditNetOfGrant g == p.asDeterminedOriginally) &&
    (if direct then x.transfer.isNone else
       x.transfer.any (fun t => t.cash > 0 && buyerPeriod x.filing t))

def electionPermitted (x : AnnualEnergyContract) :=
  let p := x.details
  let f := x.filing
  let direct := p.election == .directPay
  f.validPropertyYearNumber && f.originalOrPermittedCorrection && f.submitted.stamp ≤ f.electionDeadline.stamp &&
    x.owner != .electingPartnerForEntityProperty && inProductionTerm x &&
    (if direct then electionLive x && !x.mirrorJurisdictionClaim
     else !electionLive x) && SpecialExcise.permitted p

def annualElection (x : AnnualEnergyContract) : Option SpecialExcise.CreditShare := do
  guard (participationKnown x)
  let legacy ← (SpecialExcise.oneElection x.details).toOption
  if electionPermitted x then return legacy
  return ⟨false,none,none,false,none⟩

def calendarRegistration : EnergyRegistration :=
  ⟨⟨2025,12,31⟩,⟨2026,5,1⟩,⟨2026,4,15⟩,⟨2026,10,15⟩,false,true,true⟩

def annualTransfer (excused : Bool) : AnnualEnergyContract :=
  let t : TransferPayment := ⟨72000,⟨2024,12,31⟩,⟨2025,12,31⟩,false,false,false⟩
  ⟨SpecialExcise.transfer excused false false false,.taxablePerson,2025,calendarRegistration,
    none,none,some t,false⟩

def localGrant : AnnualEnergyContract :=
  let p := {SpecialExcise.project with
    credit := .energy,asDeterminedOriginally := 20000,paymentOrBuyerClaim := 20000,agencyFinalAllowable := none}
  ⟨p,.exempt,2025,calendarRegistration,some ⟨2025,true,none⟩,some ⟨80000,60000,40000⟩,none,false⟩

theorem grant_and_reassessment :
    ((annualElection localGrant).bind (·.shiftedBeforeReassessment)) = some 20000 ∧
    (((annualElection (annualTransfer false)).bind (·.review)).map (·.determinationYearIncreaseCents)) =
      some 600000 ∧
    (((annualElection (annualTransfer true)).bind (·.review)).map (·.determinationYearIncreaseCents)) =
      some 500000 := by decide +kernel
end TaxLaw.BusinessCreditsLaw
