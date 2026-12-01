import TaxLaw.ReviewEvidence
import TaxLaw.PreparerAssessments
import TaxLaw.ForeignEnergyExposure
import TaxLaw.ReviewCorporateSolicitationDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (SupplyChain ForeignPosition ProtectedProduct AssistanceCost screenSupplier)

inductive CreditAuthority where
  | component45X | production45Y | investment48E | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive CertifiedItem where
  | manufacturedProduct45Y | additionalManufacturedProductListedBySecretary
  | eligibleComponent45X | additionalEligibleComponentListedBySecretary
  | constituentMaterialOrSubcomponent | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq

def coveredItem (credit : CreditAuthority) (project : ProtectedProduct) (item : CertifiedItem) : Bool :=
  match credit with
  | .component45X => !BusinessCreditsLaw.powerProject project &&
      [CertifiedItem.eligibleComponent45X,.additionalEligibleComponentListedBySecretary,
        .constituentMaterialOrSubcomponent].contains item
  | .production45Y | .investment48E =>
      (project == .facility || (credit == .investment48E && project == .storage)) &&
      [CertifiedItem.manufacturedProduct45Y,.additionalManufacturedProductListedBySecretary].contains item
  | .other => false

inductive SupplierStatement where
  | cleanOriginAndNoKnowledgeOfProhibitedPriorSupplier
  | directNonPfeCosts (dollars : Nat)
  | directNonPfeMaterialCosts (dollars : Nat)
  deriving Repr, ToJson, FromJson

structure SupplierRecord where
  provided : Date
  authority : CreditAuthority
  item : CertifiedItem
  /-- Project costs exclude this single item. -/
  project : SupplyChain
  actualItem : AssistanceCost
  /-- Ownership and control at the determination date for the producer. -/
  producer : Option ForeignPosition
  statement : SupplierStatement
  fromDirectSupplier : Bool
  supplierIdAndPerjurySignature : Bool
  bothRetainSixYearsAndProduceOnRequest : Bool
  attachedToFirstClaim : Bool
  buyerKnewOrShouldKnowFalse : Bool
  supplierKnewOrShouldKnowUse : Bool
  supplierKnewOrShouldKnowError : Bool
  creditDisallowedDueToThisCertificate : Bool
  understatement6662dDollars : Nat
  taxRequiredDollars : Nat
  solelyAttributable6664aDollars : Nat
  cause : ReasonableCause
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def representedCost (q : SupplierRecord) : Option Nat :=
  match q.statement with
  | .cleanOriginAndNoKnowledgeOfProhibitedPriorSupplier => some q.actualItem.total
  | .directNonPfeCosts n => if q.authority == .component45X then none else some n
  | .directNonPfeMaterialCosts n => if q.authority == .component45X then some n else none

def conformingStatement (q : SupplierRecord) : Bool :=
  coveredItem q.authority q.project.asset q.item &&
    q.fromDirectSupplier && q.supplierIdAndPerjurySignature && (representedCost q).isSome

def certificateReliance (q : SupplierRecord) : Bool :=
  conformingStatement q && BusinessCreditsLaw.interimAllowed q.project &&
    q.attachedToFirstClaim && q.bothRetainSixYearsAndProduceOnRequest &&
    !q.buyerKnewOrShouldKnowFalse && !q.actualItem.knowledgePFE

structure RatioComparison where
  total : Nat
  certifiedNonPfe : Nat
  actualNonPfe : Nat
  thresholdPercent : Nat
  crosses : Bool
  deriving Repr, DecidableEq

def compareCredits (q : SupplierRecord) : Option RatioComparison := do
  let producer ← q.producer
  let cost ← representedCost q
  guard (q.provided.valid && cost ≤ q.actualItem.total && q.actualItem.foreign ≤ q.actualItem.total)
  let forProducer ← screenSupplier {q.project with status := producer}
  let prohibited := forProducer.specified || forProducer.influenced || forProducer.controlOfAsset
  let actual := {q.actualItem with
    knowledgePFE := q.actualItem.knowledgePFE || prohibited
    interimCertification := false}
  let asserted := {actual with knowledgePFE := false, foreign := actual.total-cost}
  let screen (entry : AssistanceCost) := screenSupplier {q.project with costs := entry :: q.project.costs}
  let corrected ← screen actual
  let reported ← screen asserted
  let threshold ← corrected.threshold
  let disqualified ← corrected.material
  let wouldDisqualify ← reported.material
  return ⟨corrected.total,reported.total-reported.foreign,corrected.total-corrected.foreign,
    threshold,disqualified && !wouldDisqualify⟩

def supplierCents (q : SupplierRecord) : Option Nat := do
  guard q.provided.valid
  let subject := coveredItem q.authority q.project.asset q.item
  let beforeThreshold := BusinessCreditsLaw.costYear q.project < 2026
  let possible := Preparers.energyFee ⟨q.provided,subject && q.supplierKnewOrShouldKnowUse,
    q.supplierKnewOrShouldKnowError,q.creditDisallowedDueToThisCertificate,
    q.understatement6662dDollars,q.taxRequiredDollars,q.solelyAttributable6664aDollars,
    q.cause == .established && !q.willfulNeglect⟩
  if possible == 0 || beforeThreshold then return 0
  guard (conformingStatement q)
  let comparison ← compareCredits q
  if !comparison.crosses then return 0
  guard (q.willfulNeglect || q.cause != .pending)
  return possible

def certificateTerms (q : SupplierRecord) : List (Norm Effect) :=
  let ratios := compareCredits q
  let amounts := ratios.getD ⟨0,0,0,0,false⟩
  let penalty := supplierCents q
  [clause (conformingStatement q) False
     (.duty "Both parties retain the certification for six years and furnish it on request."),
   clause q.attachedToFirstClaim False (.finding "Buyer may rely under the interim certification rules" (certificateReliance q)),
   clause ratios.isSome False (.units "section 7701(a)(52) minimum non-PFE percent" amounts.thresholdPercent),
   clause ratios.isSome False (.units "certified non-PFE cost dollars" amounts.certifiedNonPfe),
   clause ratios.isSome False (.units "actual non-PFE cost dollars" amounts.actualNonPfe),
   clause ratios.isSome False (.units "total cost dollars" amounts.total),
   clause ratios.isSome False (.finding "The false amount changes material-assistance eligibility" amounts.crosses),
   clause penalty.isNone False
     (.missing "Property, producer status, certificate, direct costs, applicable threshold or proof of reasonable cause."),
   clause penalty.isSome False (.cents (penalty.getD 0))]

def falseSupplierStatement : SupplierRecord :=
  let base := BusinessCreditsLaw.ordinaryFiling.supplier
  { provided := ⟨2026,1,1⟩, authority := .investment48E, item := .manufacturedProduct45Y
    project := {BusinessCreditsLaw.supplyPlant 0 with costs := []}
    actualItem := {total := 200000, foreign := 125000}
    producer := some {}, statement := .directNonPfeCosts 80000
    fromDirectSupplier := true, supplierIdAndPerjurySignature := true
    bothRetainSixYearsAndProduceOnRequest := true, attachedToFirstClaim := true
    buyerKnewOrShouldKnowFalse := true, supplierKnewOrShouldKnowUse := true
    supplierKnewOrShouldKnowError := true, creditDisallowedDueToThisCertificate := true
    understatement6662dDollars := base.understatement, taxRequiredDollars := base.taxRequired
    solelyAttributable6664aDollars := base.solelyDue, cause := .notShown, willfulNeglect := false }

def supplierPenaltyReview : Rule := rule certificateTerms falseSupplierStatement

theorem threshold_at_equality_and_strict_understatement :
    let q := falseSupplierStatement
    compareCredits q = some ⟨200000,80000,75000,40,true⟩ ∧
    certificateReliance q = false ∧ supplierCents q = some 500000 ∧
    supplierCents {q with understatement6662dDollars := 50000} = some 0 ∧
    supplierCents {q with provided := ⟨2025,12,31⟩} = some 0 ∧
    supplierCents {q with cause := .established} = some 0 ∧
    supplierCents {q with actualItem := {total := 200000,foreign := 120000}} = some 0 ∧
    supplierCents {q with producer := none} = none := by decide +kernel

end TaxLaw.ReviewCorporate
