import TaxLaw.ReviewProcedureCommon
import TaxLaw.CoalBenefitTrusts
import TaxLaw.DonorExcessBenefit

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)

/-- One economic slice, entered once even if two attribution paths reach it.
    Units can be votes, profits, or beneficial interests. -/
structure Portion where
  units : Nat
  total : Nat
  deriving Repr, ToJson, FromJson

def Portion.valid (s : Portion) := s.total > 0 && s.units ≤ s.total
def Portion.share (s : Portion) := Rat.divInt s.units s.total

inductive OwnershipLink where
  | owner
  | relative (link : CharityDuty.Relationship)
  | partner
  | repeatedFamilyOrPartner
  deriving Repr, ToJson, FromJson

structure LinkedSlice where
  proportionThroughEntities : List Portion
  linksToOwner : List OwnershipLink
  deriving Repr, ToJson, FromJson

structure ContributorsEquity where
  measure : InterestType
  slices : List LinkedSlice
  testedEntityContributed : Bool := true
  substantialWithin507d2 : Bool := true
  nonvotingStockOwnedOutsideFamilyAttribution : Bool := false
  individualContributorTrusteeOrStaff : Bool := false
  individualRelationshipToCoveredPerson : CharityDuty.Relationship := .other
  percentBPInAnotherCoalContributor : Nat := 0
  -- §4951(e)(4)(F)–(H), distinct portions held by other (A)–(E) persons.
  otherCoveredPersonsEquity : List Portion := []
  deriving Repr, ToJson, FromJson

def LinkedSlice.weight (s : LinkedSlice) :=
  s.proportionThroughEntities.foldl (fun r p => r * p.share) (1 : Rat)

def attribute267 (coal : Bool) (x : ContributorsEquity) : Option (Rat × Rat) := do
  let own := x.nonvotingStockOwnedOutsideFamilyAttribution || x.slices.any (fun s =>
    s.weight > 0 && s.linksToOwner.any (fun l => match l with | .owner => true | _ => false))
  let allowed : OwnershipLink → Bool
    | .owner => true
    | .relative link => if coal then coalTrustFamily link else CharityDuty.family link
    | .partner => x.measure == .votes && own
    | .repeatedFamilyOrPartner => false
  guard (x.slices.all (fun s => !s.proportionThroughEntities.isEmpty &&
    s.proportionThroughEntities.all Portion.valid) && x.otherCoveredPersonsEquity.all Portion.valid)
  let personal := ((x.slices.filter (fun s => s.linksToOwner.any allowed)).map LinkedSlice.weight).sum
  let others := (x.otherCoveredPersonsEquity.map Portion.share).sum
  guard ((x.slices.map LinkedSlice.weight).sum + others ≤ 1)
  let listed := x.individualContributorTrusteeOrStaff || x.percentBPInAnotherCoalContributor > 1000 ||
    coalTrustFamily x.individualRelationshipToCoveredPerson || (x.testedEntityContributed && personal * 10 > 1)
  return (personal, (if listed then personal else 0) + others)

def equityTerms (coal : Bool) (x : ContributorsEquity) : Findings :=
  match attribute267 coal x with
  | none => [showIf true (.missing "Nonoverlapping units and positive denominators at each entity level")]
  | some (personal,combined) =>
    [showIf true (.ratio personal.num personal.den),
     showIf (!coal) (.finding "§4940(d)(3)(B)(ii) owner of a substantial contributor"
       (x.testedEntityContributed && x.substantialWithin507d2 && personal * 5 > 1)),
     showIf coal (.finding "§4951(e)(4)(C) owner of a contributor"
       (x.testedEntityContributed && personal * 10 > 1)),
     showIf coal (.ratio combined.num combined.den),
     showIf coal (.finding "§4951(e)(4)(F)–(H) entity held by (A)–(E) persons" (combined * 100 > 35))]

def contributorSample (coal : Bool) : ContributorsEquity :=
  {measure := .votes, slices := [
    ⟨[⟨1,10⟩],[.owner]⟩,
    ⟨[⟨1,2⟩,if coal then ⟨2,10000⟩ else ⟨1,5⟩],[.relative .spouse,.partner]⟩]}

def equityRule (coal : Bool) := ReviewEvidence.rule (equityTerms coal) (contributorSample coal)

theorem partnership_and_generation_limits :
    let x : ContributorsEquity := {measure := .profits, slices := [
      ⟨[⟨1,10⟩],[.owner]⟩, ⟨[⟨1,20⟩],[.relative (.descendant 4)]⟩,
      ⟨[⟨1,5⟩],[.partner]⟩, ⟨[⟨1,5⟩],[.repeatedFamilyOrPartner]⟩]}
    (attribute267 false x).map Prod.fst = some (1/10) ∧
    (attribute267 true x).map Prod.fst = some (3/20) ∧
    (attribute267 true {x with measure := .votes}).map Prod.fst = some (7/20) ∧
    (attribute267 false (contributorSample false)).map Prod.fst = some (1/5) := by decide +kernel

inductive EnterpriseHolder where
  | passiveCorporationOrPartnership
  | activeCorporation (businessAssetsInsubstantial prohibitedTransaction : Bool)
  | estate (distributedAll claimsOutstanding onlyRemoteRecoveryPossible : Bool)
  | revocableTrust (grantor : Bool)
  | plan401a (investmentsControlledByDisqualifiedPersons : Bool)
  | trust (remainder : Bool)
  | split4947 (transferred : Date) (income remainder primaryInvestmentDiscretion : Bool)
  deriving Repr, ToJson, FromJson

structure BusinessSlice where
  underlying : Portion
  -- For trusts use the share of the remainder, not its actuarial fraction of corpus.
  intermediaryShare : Portion
  holder : EnterpriseHolder
  privateFoundationBeneficiary : Bool := true
  optionUnexercised : Bool := false
  powerOfAppointmentInFavorOfFoundationOrDisqualifiedPerson : Bool := false
  deriving Repr, ToJson, FromJson

def interest4943 (x : BusinessSlice) : Option Rat := do
  guard (x.underlying.valid && x.intermediaryShare.valid)
  if x.optionUnexercised then return 0
  if x.powerOfAppointmentInFavorOfFoundationOrDisqualifiedPerson then return x.underlying.share
  let through ← match x.holder with
    | .passiveCorporationOrPartnership => some true
    | .activeCorporation small abuse => some (small || abuse)
    | .estate all claim remote => some (!all || claim || !remote)
    | .revocableTrust grantor => some grantor
    | .plan401a controlled => some controlled
    | .trust remainder => some remainder
    | .split4947 transfer income rest discretion =>
      if !transfer.valid then none
      else some (rest && (!x.privateFoundationBeneficiary ||
        (transfer.stamp > (Date.mk 1969 5 26).stamp && (income || discretion))))
  return if through then x.underlying.share * x.intermediaryShare.share else 0

def businessSliceTerms (s : BusinessSlice) : Findings :=
  match interest4943 s with
  | none => [showIf true (.missing "Valid fractions and date property entered the trust")]
  | some part => [showIf true (.ratio part.num part.den),
      showIf true (.finding "Business interest counted through this holder" (part > 0)),
      showIf true (.reference "26 CFR 53.4943-8(a)–(d)")]

def trustSlice (day : Nat) (discretion : Bool) : BusinessSlice :=
  {underlying := ⟨3,5⟩, intermediaryShare := ⟨1,3⟩,
   holder := .split4947 ⟨1969,5,day⟩ false true discretion}

def businessSliceRule : ReviewEvidence.Rule :=
  ReviewEvidence.rule businessSliceTerms
    {underlying := ⟨4400,10000⟩, intermediaryShare := ⟨1,2⟩,
     holder := .passiveCorporationOrPartnership, privateFoundationBeneficiary := false}

theorem split_investment_discretion :
    interest4943 (trustSlice 26 true) = some 0 ∧
    interest4943 (trustSlice 27 false) = some 0 ∧
    interest4943 (trustSlice 27 true) = some (1/5) ∧
    interest4943 {trustSlice 27 true with optionUnexercised := true} = some 0 := by decide +kernel

structure SplitValues where
  trust : NonexemptGiftTrust
  grossFMVAtDeduction : Nat
  estateTaxesAndOtherLiabilities : Nat
  allRemainderAmountsSolelyCharitable : Bool
  allIncomeInterestsExpired : Bool
  deriving Repr, ToJson, FromJson

def splitScope (x : SplitValues) : Option (List Nat) := do
  let t := x.trust.nature
  guard (x.estateTaxesAndOtherLiabilities < x.grossFMVAtDeduction)
  let net := x.grossFMVAtDeduction - x.estateTaxesAndOtherLiabilities
  let solely := x.allRemainderAmountsSolelyCharitable
  let nature := {t with
    allAmountsValue := net
    allUnexpiredCharitable := t.allUnexpiredCharitable || (solely && x.allIncomeInterestsExpired)
    deductionForEveryRemainderNoIncome := t.deductionForEveryRemainderNoIncome && solely}
  return trust4947Reach {x.trust with nature}

def splitValueTerms (x : SplitValues) : Findings :=
  match splitScope x with
  | none => [showIf true (.missing "Positive post-liability trust value at deduction")]
  | some scope => [showIf true (.finding "§4947(a)(1) charitable trust" (scope.contains 501)),
      showIf true (.finding "§4943 under the split-interest rule" (scope.contains 4943)),
      showIf true (.finding "§4944 under the split-interest rule" (scope.contains 4944)),
      showIf x.trust.segregatedNetValue507.isSome (.duty "Account separately and use deductible segregated assets for §507(c)(2) and (g)")]

def splitSample : SplitValues := ⟨incomeTrustAt 60,110,10,false,false⟩
def splitValueRule : ReviewEvidence.Rule := ReviewEvidence.rule splitValueTerms splitSample

theorem liability_adjusted_sixty :
    (splitScope splitSample).map (·.contains 4943) = some false ∧
    (splitScope {splitSample with estateTaxesAndOtherLiabilities := 11}).map (·.contains 4943) = some true ∧
    splitScope {splitSample with estateTaxesAndOtherLiabilities := 110} = none := by decide +kernel

structure BenefitContract where
  writtenAndBinding : Bool
  disqualifiedJustBeforeContractOrLatestRenewalChangeOrCancellationDate : Bool
  considerationSpecified : Bool
  fixedAmountOrFormula : Bool
  discretionOverPaymentOrAmount : Bool
  substantiallyPerformedInPaymentYear : Bool
  deriving Repr, ToJson, FromJson

def BenefitContract.excludesFixedPayment (c : BenefitContract) :=
  c.writtenAndBinding && !c.disqualifiedJustBeforeContractOrLatestRenewalChangeOrCancellationDate &&
    c.considerationSpecified && c.fixedAmountOrFormula && !c.discretionOverPaymentOrAmount &&
    c.substantiallyPerformedInPaymentYear

structure ContingentBenefit where
  payment : DonorPayment
  amountDependsOnRevenues : Bool
  contract : Option BenefitContract
  deriving Repr, ToJson, FromJson

def contingentTerms (x : ContingentBenefit) : Findings :=
  match assessDonor x.payment with
  | none => [showIf true (.missing "Consistent contribution amounts, status and transaction dates")]
  | some a =>
    let initial := !a.entirePayment && x.contract.any BenefitContract.excludesFixedPayment
    [showIf x.amountDependsOnRevenues (.reference "26 CFR 53.4958-5 [Reserved]"),
     showIf true (.finding "§4958(c)(2) or (3) full-payment treatment" a.entirePayment),
     showIf true (.finding "General-rule fixed payment under initial contract" initial),
     showIf true (.units "§4958 excess benefit in dollars" (if initial then 0 else a.excess)),
     showIf true (.cents (if initial then 0 else ((a.taxes4958.map (·.firstCents)).getD 0 : Nat)))]

def contingentRule : ReviewEvidence.Rule :=
  ReviewEvidence.rule contingentTerms ⟨paymentToAdviser true,true,none⟩

theorem revenue_link_preserves_entire_payment :
    (assessDonor (paymentToAdviser true)).map (fun s => (s.allowableConsideration,s.excess)) = some (45000,45000) ∧
    (assessDonor (paymentToAdviser false)).map (·.excess) = some 0 ∧
    (BenefitContract.mk true false true true false true).excludesFixedPayment ∧
    !(BenefitContract.mk true false true true true true).excludesFixedPayment := by decide +kernel

end TaxLaw.ReviewProcedure
