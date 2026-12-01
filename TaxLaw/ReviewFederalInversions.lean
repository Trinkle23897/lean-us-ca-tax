import TaxLaw.ReviewFederalBasics
import TaxLaw.InversionAndFloor
import TaxLaw.GroupStockAndVoting

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (InvertedIssuer crossHolding reviewInversion adjustedAcquisition)
open Elections (Holding)
open CompanyGroupLaw (ClassLot validLot sharesHeld sharesOK)

def strictControl (h : Holding) :=
  2*h.votes.owned > h.votes.total && 2*h.value.owned > h.value.total

inductive EagMemberType where
  | domestic | foreign | exempt501 | excluded801 | investmentFundOrReit | disc | sCorporation
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Each direct link gives the first subsidiary's stock held by the parent,
    then each further subsidiary's stock held by the preceding members.
    Member types reflect other exclusions and any §1504(c) inclusion. -/
structure ForeignChain where
  parent : EagMemberType
  links : List (EagMemberType × List ClassLot)
  deriving Repr, ToJson, FromJson

def includibleType (t : EagMemberType) := t == .domestic || t == .foreign

def chainControl (q : ForeignChain) : Option Bool := do
  guard (q.links.all fun (_,lots) => lots.all validLot && sharesOK (sharesHeld lots))
  return includibleType q.parent && !q.links.isEmpty &&
    q.links.all (fun (t,lots) => includibleType t && strictControl (sharesHeld lots))

def expandedGroup : Rule :=
  follow "Common parent and direct links after §1504 adjustments"
    (fun x : ForeignChain => withFact "Valid share classes and voting and value totals"
      (chainControl x) fun b => [test "Expanded affiliated group under §7874(c)(1)" b])
    ⟨.foreign,[(.domestic,CompanyGroupLaw.twoClasses false)]⟩

theorem both_majorities_required :
    strictControl ⟨⟨50,100⟩,⟨100,100⟩⟩ = false ∧
    strictControl ⟨⟨51,100⟩,⟨51,100⟩⟩ = true ∧
    chainControl ⟨.foreign,[(.domestic,CompanyGroupLaw.twoClasses false)]⟩ = some true :=
  by decide +kernel

/-- One increment to the separately adjusted ownership fractions immediately
    after the acquisition. Values exclude any property paid on exercise. -/
structure AcquirerOption where
  underlyingValue : Nat
  exercisePrice : Nat
  overlappingClaim : Nat
  incrementalVotesIfExercised : Nat
  exerciseRemote : Bool
  issuanceOrAcquisitionAvoidsSurrogacy : Bool
  issuanceOrTransferAvoidsSurrogacy : Bool
  heldByReasonOfDomesticInterest : Bool
  deriving Repr, ToJson, FromJson

def optionEquity (o : AcquirerOption) :=
  if o.exerciseRemote || o.issuanceOrAcquisitionAvoidsSurrogacy then 0
  else o.underlyingValue - o.exercisePrice - o.overlappingClaim

def optionPower (o : AcquirerOption) :=
  if o.issuanceOrTransferAvoidsSurrogacy then o.incrementalVotesIfExercised else 0

def addOwnership (base : Examination.Share) (n : Nat) (former : Bool) : Examination.Share :=
  ⟨base.countedFormer + (if former then n else 0),base.countedTotal+n⟩

def includeOption (x : InvertedIssuer) (o : AcquirerOption) : InvertedIssuer :=
  let a := x.acquisition
  let vote := addOwnership a.vote (optionPower o) o.heldByReasonOfDomesticInterest
  let worth := addOwnership a.value (optionEquity o) o.heldByReasonOfDomesticInterest
  {x with acquisition := {a with vote := vote,value := worth}}

def optionTest (p : InvertedIssuer × AcquirerOption) : Findings :=
  let (x,o) := p
  let v := includeOption x o
  [give (.units "Incremental acquirer equity in input units" (optionEquity o)),
   give (.units "Incremental foreign voting power in input units" (optionPower o))] ++
  withFact "Valid calendar-year acquisition and otherwise adjusted vote and value fractions"
    (reviewInversion v) fun r =>
      [give (.ratio v.acquisition.value.countedFormer v.acquisition.value.countedTotal),
       give (.ratio v.acquisition.vote.countedFormer v.acquisition.vote.countedTotal),
       test "Surrogate foreign corporation after domestic corporation rule" (r.effect.acquirer == .surrogate),
       test "Acquirer treated as domestic" (r.effect.acquirer == .domestic)]

def conversionRight : AcquirerOption := ⟨100,40,10,3,false,false,false,true⟩
def acquirerOption : Rule :=
  rule (fun q : Option (InvertedIssuer × AcquirerOption) =>
    [give (.duty "Treasury prescribes appropriate rules counting similar equity interests and disregarding stock"),
     give (.reference "26 CFR 1.7874-2(h) including warrants, convertible debt, purchase contracts and forfeitable stock")] ++
    withFact "Covered acquirer option and otherwise adjusted ownership excluding that option" q optionTest)
    (some (crossHolding 70,conversionRight))

theorem options_cross_domestic_threshold :
    (reviewInversion (crossHolding 70)).map (·.effect.acquirer) = some .surrogate ∧
    (reviewInversion (includeOption (crossHolding 70) conversionRight)).map
      (·.effect.acquirer) = some .domestic ∧
    optionEquity {conversionRight with exerciseRemote := true} = 0 ∧
    optionPower {conversionRight with issuanceOrTransferAvoidsSurrogacy := true} = 3 :=
  by decide +kernel

/-- §1.7874-4(b) example for a new cash-only issue to an outsider.
    Supply holdings after §318 attribution as modified by §304(c)(3)(B).
    The first fraction disregards §§1.7874-4(b), -7(b) and -10(b). -/
structure CashShareIssue where
  relatedToAcquisition : Bool
  buyerOutsideDomesticEntity : Bool
  receivedByReasonOfDomesticInterest : Bool
  stockValue : Nat
  assetIncreaseOrLiabilityDecrease : Nat
  preExclusionFraction : Holding
  eachFormerFivePercentOwnerInEveryEagMember : List Holding
  principalAvoidancePurpose : Bool
  deriving Repr, ToJson, FromJson

def belowFive (h : Holding) :=
  20*h.votes.owned < h.votes.total && 20*h.value.owned < h.value.total

def exemptIssue (x : CashShareIssue) :=
  !x.principalAvoidancePurpose && belowFive x.preExclusionFraction &&
    x.eachFormerFivePercentOwnerInEveryEagMember.all belowFive

def disqualifiedValue (x : CashShareIssue) :=
  if x.relatedToAcquisition && x.buyerOutsideDomesticEntity && !x.receivedByReasonOfDomesticInterest &&
    !exemptIssue x then min x.stockValue x.assetIncreaseOrLiabilityDecrease else 0

def issueForCash : CashShareIssue := ⟨true,true,false,100,90,⟨⟨4,100⟩,⟨5,100⟩⟩,[],false⟩
def stockOmission : Rule :=
  follow "Acquisition-related cash issue, value, and attributed holdings under the five-percent tests"
    (fun x : CashShareIssue =>
      if sharesOK x.preExclusionFraction && x.eachFormerFivePercentOwnerInEveryEagMember.all sharesOK then
        [give (.duty "Treasury regulates disregard of stock for the surrogate determination"),
         test "De minimis exception for this cash issue" (exemptIssue x),
         give (.units "Stock value excluded from the ownership denominator" (disqualifiedValue x))]
      else [give (.missing "Valid voting and value fractions")])
    issueForCash

theorem cash_issue_de_minimis_boundary :
    let x := {issueForCash with preExclusionFraction := ⟨⟨4,100⟩,⟨4,100⟩⟩}
    disqualifiedValue issueForCash = 90 ∧ disqualifiedValue x = 0 ∧
    disqualifiedValue {x with principalAvoidancePurpose := true} = 90 :=
  by decide +kernel

/-- All signed modified amounts include the designated inversion gain and
    precede application of the §7874(a) floor, in whole dollars. -/
structure InversionBases where
  entity : InvertedIssuer
  modifiedForLoss : Int
  modifiedFor172a : Int
  modifiedFor172b : Int
  modifiedForAlternativeLoss : Int
  amtiBeforeInversionFloor : Int
  deriving Repr, ToJson, FromJson

def inversionBases (x : InversionBases) : Findings :=
  withFact "Valid calendar-year expatriation facts and ownership fractions" (reviewInversion x.entity) fun r =>
    let a := adjustedAcquisition x.entity
    match r.effect.taxableAfterFloorIfApplicable with
    | none => [test "Inversion-gain floor applies to entity in 2025" false]
    | some adjusted =>
      let gain : Int := a.inversionGain
      [give (.units "Taxable income after floor" adjusted),
       give (.units "Taxable income for §55(b)(1)(D) before floor" a.otherwiseTaxableIncome),
       give (.units "Net operating loss after excluding gain" (max 0 (gain - x.modifiedForLoss))),
       give (.units "Income base for §172(a)(2)(B)(ii)(I)" (x.modifiedFor172a-gain)),
       give (.units "Income base for §172(b)(2) before other limits" (x.modifiedFor172b-gain)),
       give (.units "Modified income for alternative tax NOL" (x.modifiedForAlternativeLoss-gain)),
       give (.units "AMTI with inversion floor" (max gain x.amtiBeforeInversionFloor))]

def surrogateBases : InversionBases := ⟨crossHolding 70,12000,19000,19000,20000,22000⟩
def inversionLossRules : Rule :=
  follow "2025 entity and adjusted §172 and alternative minimum tax bases before floors"
    inversionBases surrogateBases

theorem loss_preserved_under_minimum :
    ((inversionBases surrogateBases).map judge)[2]? =
      some (.enacted (.units "Net operating loss after excluding gain" 13000)) ∧
    ((inversionBases surrogateBases).map judge)[6]? =
      some (.enacted (.units "AMTI with inversion floor" 25000)) ∧
    (inversionBases {surrogateBases with entity := crossHolding 80}).length = 1 :=
  by decide +kernel

end TaxLaw.ReviewFederal
