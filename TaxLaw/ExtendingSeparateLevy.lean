import TaxLaw.SeparateRoll
import TaxLaw.CountyBooksAndBills

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure LevyItem where
  realValue : Nat
  personalValue : Nat
  ratesPPM : List Nat
  combined : Bool
  evenCentOrder : Bool
  oddToSecond : Bool
  splitPersonal : Bool
  deriving Repr, ToJson, FromJson
def extendAssessment (x : LevyItem) (v : Nat) :=
  let rates := if x.combined then [x.ratesPPM.sum] else x.ratesPPM
  (rates.map (CountyCharge.truncate x.evenCentOrder v)).sum
def rollInstallments (x : LevyItem) :=
  California.Property.installments (extendAssessment x x.realValue) (extendAssessment x x.personalValue) x.oddToSecond x.splitPersonal
theorem extended_tax_preserved (x : LevyItem) :
    (rollInstallments x).1 + (rollInstallments x).2 = extendAssessment x x.realValue + extendAssessment x x.personalValue :=
  California.Property.installments_preserve _ _ _ _
def rollExtensionRows (src : String) (p : List LevyItem × Bool) : Plan RegionalEffect :=
  let amounts := p.1.map rollInstallments
  let left := (amounts.map Prod.fst).sum
  let right := (amounts.map Prod.snd).sum
  let amount := regionalAmount true
  ⟨src,[regionalRow true "Auditor enters levy.",
    regionalRow true "Tax column truncates fractions of cents." ++ amounts.flatMap (fun a => amount (a.1+a.2)),
    regionalRow true "Installments by assessment." ++ amounts.flatMap (fun a => amount a.1 ++ amount a.2),
    amount (left+right) ++ amount left ++ amount right,
    regionalRow p.2 "New machine roll permitted with equalization adjustments."]⟩
structure LeasedPortion where
  lienDate : Date
  requestedByEitherOn : Date
  writtenSeparateOwnership : Bool
  differentOwners : Bool
  eitherInterestTransferred : Bool
  eitherCanceledOrStopped : Bool
  agriculturalOrStateAssessed : Bool
  leaseOrMemoRecorded : Bool
  monthsIncludingOptions : Nat
  paysOrReimbursesTaxes : Bool
  noCrossExceptBearingPartition : Bool
  eachDedicatedStreetFrontage : Bool
  leaseInForce : Bool
  assessLessor : Bool
  deriving Repr, ToJson, FromJson
def leaseAssessmentRows (src : String) (p : LeasedPortion) : Plan RegionalEffect :=
  let prior := p.requestedByEitherOn.valid && p.lienDate.valid && p.requestedByEitherOn.stamp<p.lienDate.stamp && !p.eitherCanceledOrStopped
  let attest := prior && p.differentOwners && p.writtenSeparateOwnership && !p.eitherInterestTransferred
  let lease := prior && !p.agriculturalOrStateAssessed && p.leaseOrMemoRecorded && p.monthsIncludingOptions≥180 &&
    p.paysOrReimbursesTaxes && p.noCrossExceptBearingPartition && p.eachDedicatedStreetFrontage && p.leaseInForce
  if src=="2188.2" then ⟨src,[regionalRow attest "Assess to distinct assessees.",
    regionalRow attest "Statement continues without annual renewal until transfer or cancellation by either owner."]⟩
  else ⟨src,[regionalRow lease "Separate leased and remaining land and improvements through expiration or written stop request.",
    regionalRow lease "Assessor may choose lessor or lessee." ++
      regionalRow (lease && p.assessLessor) "Mail each notice and bill care of lessee or copy lessee at latest known address."]⟩
structure DevelopmentShare where
  planned11003 : Bool
  dividedUnderAmendedRule : Bool
  singleTaxArea : Bool
  entireBeneficialOwnershipReserved : Bool
  separateLotAndImprovements : Nat
  commonShareRetainedValue : Nat
  newBaseForTransferredOrConstructedShare : Nat
  unitShownBeforeCreation : Bool
  planRecorded : Option Date
  finalOrParcelMapRecorded : Bool
  declarationRecorded : Bool
  ownerRequestsExemptionWithPlan : Bool
  actuallySeparated : Bool
  deriving Repr, ToJson, FromJson
def developmentRows (src : String) (p : DevelopmentShare) : Plan RegionalEffect :=
  let conditions := p.singleTaxArea && p.entireBeneficialOwnershipReserved
  let planned := p.planned11003 && p.dividedUnderAmendedRule && conditions
  let amount := regionalAmount planned
  let value := p.separateLotAndImprovements+p.commonShareRetainedValue+p.newBaseForTransferredOrConstructedShare
  let application := p.planRecorded.any (fun d => d.valid && d.stamp>19900101)
  let condo := application && p.unitShownBeforeCreation && !p.ownerRequestsExemptionWithPlan &&
    p.finalOrParcelMapRecorded && p.declarationRecorded
  let lien := regionalRow (condo && p.actuallySeparated)
  if src=="2188.5" then ⟨src,[amount value,amount p.separateLotAndImprovements,amount p.commonShareRetainedValue,
    amount p.newBaseForTransferredOrConstructedShare,regionalRow planned "Lien only on lot and appurtenant proportion, including stock or membership rights.",
    parcelTest conditions,parcelTest p.singleTaxArea,parcelTest p.entireBeneficialOwnershipReserved,
    seek (p.planned11003 && !p.dividedUnderAmendedRule) "Use law before 1984 Chapter 407 division."]⟩
  else ⟨src,[regionalRow condo "May assess proposed condominium units separately.",parcelTest p.finalOrParcelMapRecorded,
    parcelTest (p.planRecorded.any Date.valid),parcelTest p.declarationRecorded,lien "Unit lien only.",
    lien "Covers undivided realty interest coupled with separately owned unit space.",
    regionalRow (application && p.ownerRequestsExemptionWithPlan) "Use §2188.3 only.",parcelTest application]⟩
end TaxLaw.StateProcedureLaw
