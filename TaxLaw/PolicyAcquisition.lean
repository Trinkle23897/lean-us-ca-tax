import TaxLaw.CasualtyTax
namespace TaxLaw.Insurers
open Lean SourceReading

inductive PensionContract where
  | trust401aAnd501aOrPredecessorAtEntry | plan403aOrPredecessorAtEntry
  | ownEmployeesPlanMeetsListed401a | employerRetirementAnnuityListed
  | iraTrustOrIndividualRetirementAnnuity | governmentOrEligible457bOrSatisfyingObligation
  | other
  deriving DecidableEq, Repr, ToJson, FromJson
def pension818 (p : PensionContract) := p != .other
def retirementContracts : Article "US:818" := ⟨direct (fun _ => true) pension818⟩

inductive Contract where
  | life | annuity | noncancelableOrGuaranteedRenewableAH | combination | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Sales where
  underlying : Contract
  pension : PensionContract
  flightQualifiedForeignMSAorHSA : Bool
  qualifiedLongTermCarePartOrRider : Bool
  employeesMembersOrSimilar : Bool
  groupPremiums : Bool
  beneficiariesOtherThanEmployerOrOrganization : Bool
  gross803 : Nat
  returnAndReinsurance848 : Nat
  deriving Repr, ToJson, FromJson

def acquisitionRate (x : Sales) :=
  if x.underlying == .other || pension818 x.pension || x.flightQualifiedForeignMSAorHSA then 0
  else if x.qualifiedLongTermCarePartOrRider then 920
  else if x.underlying == .annuity then 209
  else if x.underlying == .life && x.employeesMembersOrSimilar && x.groupPremiums &&
    x.beneficiariesOtherThanEmployerOrOrganization then 245
  else 920

def weight (x : Sales) := ((x.gross803:Int)-x.returnAndReinsurance848)*acquisitionRate x
def signedCents (dollarBP : Int) :=
  if dollarBP ≥ 0 then (dollarBP+50)/100 else -((-dollarBP+50)/100)
def fastGroupCents (specifiedGroupCents : Nat) :=
  min specifiedGroupCents (500000000-(specifiedGroupCents-1000000000))

-- Apply a new negative amount to the most recent unamortized balances first.
def reduceLatest (negative : Nat) : List Nat → List Nat
  | [] => []
  | a::as => (a-negative)::reduceLatest (negative-a) as

theorem negative_balance (k : Nat) (newestFirst : List Nat) :
    (reduceLatest k newestFirst).sum + min k newestFirst.sum = newestFirst.sum := by
  induction newestFirst generalizing k with
  | nil => simp [reduceLatest]
  | cons n ns ih =>
    simp only [reduceLatest,List.sum_cons]
    have hn := ih (k-n)
    omega

theorem group_phaseout (n : Nat) :
    fastGroupCents n ≤ 500000000 ∧
    (n ≥ 1500000000 → fastGroupCents n = 0) ∧
    (n ≤ 500000000 → fastGroupCents n = n) := by unfold fastGroupCents; omega

structure Acquisition where
  premiumClasses : List Sales
  priorUnusedNegativeCents : Nat
  remainingCentsNewestFirst : List Nat
  annualAmortizationOnRemainingAfterAnyReductionCents : Nat
  otherMembersSpecifiedCents : Nat
  ownReinsurancePortionOfSpecifiedCents : Nat
  generalDeductionsCents : Nat
  checkedClassificationAndCarryRules : Bool
  deriving Repr, ToJson, FromJson
structure Amortized where
  ratesBP : List Nat
  netRequiredCents : Int
  capitalizedCents : Nat
  balanceAfterNegativeCents : List Nat
  unusedNegativeCents : Nat
  acceleratedReleaseCents : Nat
  new60MonthBaseCents : Nat
  new180MonthBaseCents : Nat
  statutoryFirstSixMonthsCents : Nat
  scheduleGFirstYearCents : Nat
  totalDeductibleCents : Nat
  deriving DecidableEq, Repr, ToJson

def purchaseCosts (x : Acquisition) : Except String Amortized := do
  let amount := signedCents (x.premiumClasses.map weight).sum
  let required := amount.toNat
  let negative := (-amount).toNat
  let c := min x.generalDeductionsCents (required-x.priorUnusedNegativeCents)
  let past := x.remainingCentsNewestFirst
  let early := min negative past.sum
  let left := reduceLatest negative past
  let rem := negative-early + (x.priorUnusedNegativeCents-required)
  let others := x.otherMembersSpecifiedCents
  let rein := x.ownReinsurancePortionOfSpecifiedCents
  if !x.checkedClassificationAndCarryRules || rein > c || (rein > 0 && others > 0) ||
    x.annualAmortizationOnRemainingAfterAnyReductionCents > left.sum then
    throw "Establish specified contract categories, prior amortization and unused negatives. Mixed controlled-group reinsurance and elections out of the cap are outside this example."
  let groupAmount := c+others
  let fast := if groupAmount == 0 then 0 else min (c-rein) (fastGroupCents groupAmount*c/groupAmount)
  let slow := c-fast
  let exact := (3*fast+slow+15)/30
  let form := (1000*fast+334*slow+5000)/10000
  let deduct := x.generalDeductionsCents-c + form + early + x.annualAmortizationOnRemainingAfterAnyReductionCents
  return ⟨x.premiumClasses.map acquisitionRate,amount,c,left,rem,early,fast,slow,exact,form,deduct⟩

def policyCosts : Article "US:848" := ⟨direct Acquisition.checkedClassificationAndCarryRules purchaseCosts⟩

def newPolicies (k : Contract) (gross returns : Nat) : Sales :=
  ⟨k,.other,false,false,false,false,false,gross,returns⟩
def portfolio (otherInsurers : Nat) : Acquisition :=
  ⟨[newPolicies .life 100000000 0],0,[],0,otherInsurers*100,0,1280000000,true⟩
def canceledPolicies (many := false) : Acquisition :=
  ⟨[newPolicies .life 800000 (if many then 2500000 else 1800000),newPolicies .annuity 500000 0],
     0,[1900000,5800000,3000000],0,0,0,12000000,true⟩
end TaxLaw.Insurers
