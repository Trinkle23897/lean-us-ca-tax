import TaxLaw.DeferredRent

namespace TaxLaw.Accounts
open SourceReading Lean
open California (Date)

structure Reserve where
  electedQualifiedAssetsAndPortion : Bool
  firstYear : Bool
  opening : Nat
  interestCompoundedAtApplicableRates : Nat
  currentCostDisturbedOrProducedThisYear : Nat
  closingOrReclamationCash : Nat
  totalEligibleCurrentCosts : Nat
  completionRevocationDisposal : Bool

def reserveAmounts (q : Reserve) :=
  let atOpen := if q.firstYear then 0 else q.opening+q.interestCompoundedAtApplicableRates
  let added := q.currentCostDisturbedOrProducedThisYear
  let pre := atOpen + added
  let left := pre - q.closingOrReclamationCash
  (added+(q.closingOrReclamationCash-pre),left-q.totalEligibleCurrentCosts,min q.totalEligibleCurrentCosts left)

def yearlyReserve : Article "US:468" :=
  ⟨direct (fun x : Reserve => x.electedQualifiedAssetsAndPortion && !x.completionRevocationDisposal) reserveAmounts⟩

theorem reserve_ties (x : Reserve) :
    let d := reserveAmounts x
    (if x.firstYear then 0 else x.opening+x.interestCompoundedAtApplicableRates)+d.1 =
       x.closingOrReclamationCash+d.2.1+d.2.2 := by simp only [reserveAmounts]; omega

inductive TypeOfFund where | nuclear | designated
  deriving DecidableEq, Repr, ToJson, FromJson

structure Tort where
  orderExtinguishesLiability : Bool
  restrictedPayments : Bool
  independent : Nat
  administratorCount : Nat
  personalDeathOrPropertyInjury : Bool
  noRetainedInterest : Bool
  elected : Bool
  excludedLiability : Bool
  actuallyRecoverableOrRelatedPaper : Nat
  insuranceSettledUntaxed : Nat
  deriving Repr, ToJson, FromJson

def designated (q : Tort) :=
  q.orderExtinguishesLiability && q.restrictedPayments && q.independent ≤ q.administratorCount &&
    2*q.independent > q.administratorCount && q.personalDeathOrPropertyInjury &&
    q.noRetainedInterest && q.elected && !q.excludedLiability

structure Nuclear where
  electedCostAndFundQualified : Bool
  authorizedLimit : Nat
  priorOrdinaryContributions : Nat
  paidFor2025WithinAllowedPeriod : Bool
  economicPerformanceCosts : Nat
  deemedInclusionsExcludingAuthorizedCosts : Nat
  deriving Repr, ToJson, FromJson

inductive Setup where | plant (state : Nuclear) | settlement (court : Tort)
  deriving Repr, ToJson, FromJson

structure ReturnOfFund where
  arrangement : Setup
  payment : Nat
  modifiedGrossAfterPermittedExpensesUS : Nat
  modifiedGrossAfterPermittedExpensesCA : Nat
  californiaAndFederalFundItemsReviewed : Bool
  deriving Repr, ToJson, FromJson

structure TaxedFund where
  kind : TypeOfFund
  qualifiedPayment : Nat
  passedFundLimit : Nat
  ownerEligibleExpenses : Nat
  ownerIncome : Nat
  usFundTax : Nat
  caFundTax : Nat
  deriving DecidableEq, Repr, ToJson

def assessFund (x : ReturnOfFund) : Option TaxedFund :=
  if !x.californiaAndFederalFundItemsReviewed then none else
  let rate := if let .plant _ := x.arrangement then 2000 else 3700
  let us := DRD.ratio rate 10000 x.modifiedGrossAfterPermittedExpensesUS
  let ca := DRD.ratio 884 10000 x.modifiedGrossAfterPermittedExpensesCA
  match x.arrangement with
  | .plant n =>
    if !n.electedCostAndFundQualified || n.priorOrdinaryContributions > n.authorizedLimit then none
    else
      let maxAllowed := n.authorizedLimit - n.priorOrdinaryContributions
      let payment := if n.paidFor2025WithinAllowedPeriod then min x.payment maxAllowed else 0
      if n.paidFor2025WithinAllowedPeriod && x.payment > maxAllowed then none
      else some ⟨.nuclear,payment,payment,n.economicPerformanceCosts,n.deemedInclusionsExcludingAuthorizedCosts,us,ca⟩
  | .settlement q =>
    if !designated q || q.actuallyRecoverableOrRelatedPaper > 0 || q.insuranceSettledUntaxed > x.payment then none
    else some ⟨.designated,x.payment,x.payment-q.insuranceSettledUntaxed,0,0,us,ca⟩

def previewFund (ca : Bool) (category : TypeOfFund) :=
  direct (fun x : ReturnOfFund => (assessFund x).any (fun r => r.kind == category))
    (fun x => (assessFund x).map fun s =>
      (s.qualifiedPayment,s.passedFundLimit,s.ownerEligibleExpenses,s.ownerIncome,
       if ca then s.caFundTax else s.usFundTax))

def nuclearReserve : Article "US:468A" := ⟨previewFund false .nuclear⟩
def tortReserve : Article "US:468B" := ⟨previewFund false .designated⟩
def nuclearFundCA : Article "CA:24690" := ⟨previewFund true .nuclear⟩
def tortFundCA : Article "CA:24693" := ⟨previewFund true .designated⟩

def calculateFund (x : ReturnOfFund) : Except String TaxedFund := do
  if let some b := assessFund x then return b
  throw "Check qualification, fund election, scope, applicable ruling and designation. Other regulated settlement funds require separate review"

def fundCase (nuclear : Bool) : ReturnOfFund :=
  let e := if nuclear then Setup.plant ⟨true,110000,10000,true,20000,20000⟩
    else .settlement ⟨true,true,2,3,true,true,true,false,0,12000⟩
  ⟨e,100000,20000,20000,true⟩

theorem two_funds :
    assessFund (fundCase true) = some ⟨.nuclear,100000,100000,20000,20000,4000,1768⟩ ∧
    assessFund (fundCase false) = some ⟨.designated,100000,88000,0,0,7400,1768⟩ := by decide +kernel

end TaxLaw.Accounts
