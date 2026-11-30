import TaxLaw.SpecialCompromise
import TaxLaw.SettlementVoting
import TaxLaw.FranchiseReviewGrounds
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive CompromiseProgram where
  | income | sales | excise (charge : SharedRemedies.Charge)
  deriving Repr, DecidableEq, ToJson, FromJson
def administeredPart : CompromiseProgram → String
  | .income => "10.2" | .sales => "1" | .excise .timber => "18.5"
  | .excise (.program .tobacco) => "13" | .excise (.program .alcohol) => "14"
  | .excise (.program .energy) => "19" | .excise (.program .phone) => "20"
  | .excise (.program .hazard) => "22" | .excise (.program .waste) => "23"
  | .excise (.program .oil) => "24" | .excise (.program .tank) => "26"
  | .excise (.program .feeCollect) => "30" | .excise (.program .diesel) => "31"
  | .excise (.program .useFuel) => "3"
def underlyingParts (program : CompromiseProgram) : List String :=
  match program with
  | .income => ["10","11"] | .sales => ["1","1.5","1.6","1.7"]
  | other => [administeredPart other]
def qualifyingArticles : CompromiseProgram → List Nat
  | .income => [] | .sales => [6481,6511,6561] | .excise k => SharedRemedies.sections k
def qualifyingSuccessor : CompromiseProgram → Option Nat
  | .income => none | .sales => some 6811 | .excise k => SharedRemedies.successorSection k
def hasEvasionLimit : CompromiseProgram → Bool
  | .income | .sales => false | .excise k => SharedRemedies.antiEvasion k
def offersBuyerRoute : CompromiseProgram → Bool
  | .income => false | .sales => true | .excise k => SharedRemedies.buyerRoute k
inductive OfferText where
  | standing | until2028 | from2028
  deriving Repr, DecidableEq
def inOfferEdition (k : CompromiseProgram) (text : OfferText) (d : Date) :=
  d.valid && match text with
    | .standing => (qualifyingArticles k).isEmpty &&
        d.stamp ≥ (if k == .income then 20110101 else 20111001)
    | .until2028 => !(qualifyingArticles k).isEmpty && d.stamp ≥ 20230101 && d.stamp < 20280101
    | .from2028 => !(qualifyingArticles k).isEmpty && d.stamp ≥ 20280101
structure OfferAmounts where
  charges : SettlementAmounts
  additions : Nat
  other : Nat
  deriving Repr, ToJson, FromJson
def OfferAmounts.sum (a : OfferAmounts) := a.charges.sum + a.additions + a.other
def eachWithin (tender unpaid : OfferAmounts) :=
  tender.charges.principal ≤ unpaid.charges.principal && tender.charges.penalty ≤ unpaid.charges.penalty &&
  tender.charges.interest ≤ unpaid.charges.interest && tender.additions ≤ unpaid.additions && tender.other ≤ unpaid.other
structure CompromisedDebt where
  underlyingPart : String
  relatedAmountsAssessedUnderPart : String
  decisionFinalOn : Option Date
  unpaid : OfferAmounts
  offerAllocation : OfferAmounts
  fraudOrEvasionPenaltyCents : Nat
  postedCents : Nat
  deriving Repr, ToJson, FromJson
def principalReduction (d : CompromisedDebt) := d.unpaid.charges.principal - d.offerAllocation.charges.principal
def publicReduction (d : CompromisedDebt) :=
  principalReduction d + (d.unpaid.charges.penalty - d.offerAllocation.charges.penalty)
def finalDebtBy (k : CompromiseProgram) (d : CompromisedDebt) (day : Date) :=
  (underlyingParts k).contains d.underlyingPart && day.valid &&
  d.decisionFinalOn.any (fun f => f.valid && f.stamp ≤ day.stamp) && d.unpaid.sum > 0 &&
    (d.unpaid.sum == d.unpaid.charges.principal || d.relatedAmountsAssessedUnderPart == administeredPart k)

inductive OfferBuyer where
  | tobaccoConsumer | serviceUserConsumer | oilOrPetroleumOwner | useTaxConsumer
  | exemptBusOperator | governmentEntity | qualifiedHighwayVehicleOperator | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive PriorInterest where
  | directlyRecipient | associatedTransferor | associatedSimilarBusiness | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson
structure PriorCompromise where
  recipient : PriorInterest
  obtainedUnderSameQualifiedProvision : Bool
  substantiallySimilarTransactions : Bool
  deriving Repr, ToJson, FromJson
structure OfferOrigin where
  discontinuedOrTransferred : Bool
  controlsOrAssociatedWithTransfer : Bool
  controlsOrAssociatedWithSimilarBusiness : Bool
  discontinuedTimberHarvest : Bool
  primaryResidenceOnTimberProperty : Bool
  outOfStateUntaxedTobaccoForOwnUse : Bool
  signedNoFurtherOutOfStatePurchasesUnderPerjury : Bool
  continuesPurchasesAfterOath : Bool
  seeksQualifiedCompromise : Bool
  articleStartsAt : Nat
  noReimbursementEvidenceFoundByAgency : Bool
  buyer : OfferBuyer
  subjectToSpecifiedPermitOrRegistration : Bool
  usedDyedDieselOnHighway : Bool
  prior : List PriorCompromise
  deriving Repr, ToJson, FromJson
def repeatedCompromise (role : PriorInterest) (p : OfferOrigin) :=
  p.prior.any fun prior => prior.recipient == role && prior.obtainedUnderSameQualifiedProvision &&
     prior.substantiallySimilarTransactions
def repeatBar (p : OfferOrigin) :=
  repeatedCompromise .directlyRecipient p || repeatedCompromise .associatedTransferor p ||
    repeatedCompromise .associatedSimilarBusiness p
-- The closed-account criterion follows CDTFA's published program and
-- FAQ, which exclude association with either business.
def formerOwner (p : OfferOrigin) :=
  p.discontinuedOrTransferred && !p.controlsOrAssociatedWithTransfer && !p.controlsOrAssociatedWithSimilarBusiness
def ceasedHarvest (p : OfferOrigin) := p.discontinuedTimberHarvest && !p.primaryResidenceOnTimberProperty
def ordinaryOfferBasis (k : CompromiseProgram) (p : OfferOrigin) : Bool :=
  match k with
  | .income => true
  | .excise .timber => ceasedHarvest p
  | .excise (.program .tobacco) => formerOwner p || p.outOfStateUntaxedTobaccoForOwnUse
  | _ => formerOwner p
def unreimbursedOffer (k : CompromiseProgram) (p : OfferOrigin) :=
  (qualifyingArticles k).contains p.articleStartsAt && p.noReimbursementEvidenceFoundByAgency
def offerSuccessor (k : CompromiseProgram) (p : OfferOrigin) :=
  qualifyingSuccessor k == some p.articleStartsAt
def qualifyingBuyer (k : CompromiseProgram) (p : OfferOrigin) : Bool :=
  let registered := p.subjectToSpecifiedPermitOrRegistration
  (qualifyingArticles k).contains p.articleStartsAt &&
    (match k with
    | .sales => p.buyer == .useTaxConsumer && !registered
    | .excise (.program .tobacco) => p.buyer == .tobaccoConsumer && !registered
    | .excise (.program .phone) => p.buyer == .serviceUserConsumer && !registered
    | .excise (.program .oil) => p.buyer == .oilOrPetroleumOwner && !registered
    | .excise (.program .diesel) =>
       p.usedDyedDieselOnHighway &&
       [OfferBuyer.exemptBusOperator,.governmentEntity,.qualifiedHighwayVehicleOperator].contains p.buyer
    | _ => false)
def qualifiedBasis (k : CompromiseProgram) (p : OfferOrigin) :=
  unreimbursedOffer k p || offerSuccessor k p || qualifyingBuyer k p
def basisForOffer (k : CompromiseProgram) (text : OfferText) (p : OfferOrigin) :=
  if p.seeksQualifiedCompromise then
    text == .until2028 && qualifiedBasis k p && !repeatBar p
  else ordinaryOfferBasis k p
def formerOwnerExample : OfferOrigin :=
  ⟨true,false,false,true,false,false,false,false,false,0,false,.other,false,false,[]⟩
def successorOfferExample : OfferOrigin :=
  {formerOwnerExample with discontinuedOrTransferred := false, seeksQualifiedCompromise := true, articleStartsAt := 6811}
theorem two_editions_do_not_overlap (k : CompromiseProgram) (day : Date) :
    ¬(inOfferEdition k .until2028 day ∧ inOfferEdition k .from2028 day) := by
  simp only [inOfferEdition, Bool.and_eq_true,decide_eq_true_eq]
  omega
theorem successor_and_repeated_offer :
    let p := successorOfferExample
    basisForOffer .sales .until2028 p ∧ !basisForOffer .sales .from2028 p ∧
    !basisForOffer (.excise (.program .oil)) .until2028 p ∧
    !basisForOffer .sales .until2028 {p with prior := [⟨.associatedTransferor,true,true⟩]} ∧
    basisForOffer .sales .until2028 {p with prior := [⟨.associatedTransferor,true,false⟩]} ∧
    inOfferEdition .sales .from2028 ⟨2028,1,1⟩ := by decide +kernel
theorem diesel_buyer_or_registration :
    let p := {formerOwnerExample with buyer := .qualifiedHighwayVehicleOperator,articleStartsAt := 60310}
    !qualifyingBuyer (.excise (.program .diesel)) p ∧
    qualifyingBuyer (.excise (.program .diesel)) {p with usedDyedDieselOnHighway := true} ∧
    !qualifyingBuyer .sales {p with buyer := .useTaxConsumer,articleStartsAt := 6481,subjectToSpecifiedPermitOrRegistration := true} :=
   by decide +kernel
end TaxLaw.StateProcedureLaw
