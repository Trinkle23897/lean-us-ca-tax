import TaxLaw.RelievingParcelCharges

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure EscheatedParcel where
  lienDay : Date
  escheatOrDecree : Date
  knownDescriptionMissingHeirs : Bool
  undescribed : Bool
  claim : Option Date
  allowed : Option Date
  stateSale : Option Date
  asOf : Date
  taxes : Nat
  otherRedemptionEstimated : Nat
  saleAmount : Nat
  award : Nat
  boardOrdersAndDAConsentsInWriting : Bool
  deathCertifiedBeforeTaxSale : Bool
  administratorInvestigated : Bool
  higherPriorityAssumes : Bool
  estateValue : Nat
  otherSecuredLiens : Nat
  probateCost : Nat
  probateDone : Bool
  collectorNotifiedInWriting : Bool
  deriving Repr, ToJson, FromJson
def escheatRows (src : String) (p : EscheatedParcel) : Plan RegionalEffect :=
  let d := p.escheatOrDecree
  let ok := withinProgram p.lienDay p.asOf d && d.stamp>p.lienDay.stamp
  let known := ok && p.knownDescriptionMissingHeirs && !p.undescribed
  let expires := Procedure.months d 60
  let within := fun q => paidByDate p.asOf q && q.any (withinProgram d expires)
  let sold := known && within p.stateSale
  let claimed := within p.claim
  let allowed := claimed && paidByDate p.asOf p.allowed && p.allowed.any (fun t => paidByDate t p.claim)
  let unclaimed := known && !sold && !claimed && p.asOf.stamp>expires.stamp
  let proceeds := sold && allowed && p.claim.any (fun t => paidByDate t p.stateSale)
  let estimate := p.taxes+p.otherRedemptionEstimated
  let hidden := ok && !p.knownDescriptionMissingHeirs && p.undescribed
  let investigate := hidden && p.deathCertifiedBeforeTaxSale
  let handle := investigate && p.administratorInvestigated && !p.higherPriorityAssumes
  let low := p.estateValue<p.taxes+p.otherSecuredLiens+p.probateCost
  if src=="4986.5" then ⟨src,[dueOn known expires ++ regionalRow (known && !sold && !allowed && p.asOf.stamp≤expires.stamp) "Withhold taxes.",
    regionalRow unclaimed "Obtain board order and written DA consent." ++
      regionalAmount (unclaimed && p.boardOrdersAndDAConsentsInWriting) p.taxes,
    startsOn (known && !sold && allowed) (p.allowed.getD d) ++ regionalAmount (known && !sold && allowed) p.taxes,
    regionalRow sold "Credit estate sale proceeds and cancel taxes." ++ regionalAmount sold p.saleAmount ++ regionalAmount sold p.taxes ++
      regionalRow proceeds "Controller withholds and remits redemption estimate. Then claimant balance." ++
      regionalAmount proceeds (min p.award estimate) ++ regionalAmount proceeds (p.award-estimate) ++
      seek (proceeds && p.award<estimate) "Redemption estimate exceeds award."]⟩
  else ⟨src,[regionalRow hidden "Taxes and title at lawful tax sale valid, including earlier transactions.",
    regionalRow investigate "Notify residence and situs public administrators. Residence administrator takes control and investigates probate.",
    regionalRow (handle && !low) "Commence summary or formal probate immediately." ++
      regionalRow (handle && !low && !p.probateDone) "Withhold tax sale through completion.",
    regionalRow (handle && low) "Notify collector in writing of investigation and insufficient equity." ++
      regionalRow (handle && low && p.collectorNotifiedInWriting) "Tax sale may proceed."]⟩
def missingHeir (known : Bool) : EscheatedParcel :=
  ⟨⟨2020,1,1⟩,⟨2020,2,15⟩,known,!known,some ⟨2025,2,10⟩,some ⟨2025,4,9⟩,
    if known then some ⟨2024,12,18⟩ else none,⟨2025,5,17⟩,85000,28000,900000,900000,
    true,true,true,false,900000,795000,95000,false,true⟩
structure DefaultCancellation where
  lienDeclaration : Option Date
  taxPaid : Option Date
  lawfullyCanceled : Bool
  validButPostLevyDefect : Bool
  auditorApprovesCancellation : Bool
  actuallyCanceledDefault : Bool
  under3446 : Bool
  declaredPower3691 : Bool
  powerVoidByLaterError : Bool
  auditorApprovesPowerCancellation : Bool
  deriving Repr, ToJson, FromJson
def defaultCancellationRows (src : String) (p : DefaultCancellation) : Plan RegionalEffect :=
  let paid := p.lienDeclaration.any fun d => p.taxPaid.any (fun t => t.valid && t.stamp<d.stamp)
  let allowed := p.lienDeclaration.any Date.valid && (paid || p.lawfullyCanceled || p.validButPostLevyDefect) && p.auditorApprovesCancellation
  let canceled := allowed && p.actuallyCanceledDefault
  let sale := p.declaredPower3691 && (canceled || p.powerVoidByLaterError) && p.auditorApprovesPowerCancellation
  let record := fun ok => regionalRow ok "Enter cancellation and date on abstract or electronic records."
  if src=="4991" then ⟨src,[parcelTest (p.lienDeclaration.any Date.valid),parcelTest paid,parcelTest p.lawfullyCanceled,
    parcelTest p.validButPostLevyDefect ++ regionalRow allowed "Collector cancels default declaration." ++ record allowed,
    regionalRow (allowed && !p.under3446) "Send copy on prescribed form to Controller."]⟩
  else ⟨src,[regionalRow sale "Cancel power in Controller form. Acknowledge and record with county recorder free of charge.",record sale]⟩

structure PublicLandPatent where
  taxSaleToStateControllerDeed : Bool
  swampOrOverflow : Bool
  possessionClaimUS : Bool
  unpaidFinalUS : Bool
  unpaidStatePurchase : Bool
  assessedUnpaid : Bool
  verifiedOwnerApplication : Bool
  filedRegisterOrLandsCommissionNoTitleCertificate : Bool
  acquiredTitleAfter : Bool
  retainedInterest : Bool
  possessedAfter : Bool
  deriving Repr, ToJson, FromJson
def landAssessmentVoided (p : PublicLandPatent) :=
  let land := RollRepair.publicLand p.possessionClaimUS p.unpaidFinalUS p.unpaidStatePurchase
  RollRepair.cancelLand (land && p.assessedUnpaid) p.verifiedOwnerApplication
    p.filedRegisterOrLandsCommissionNoTitleCertificate p.acquiredTitleAfter p.retainedInterest p.possessedAfter
def patentRows (src : String) (p : PublicLandPatent) : Plan RegionalEffect :=
  let land := RollRepair.publicLand p.possessionClaimUS p.unpaidFinalUS p.unpaidStatePurchase
  let excluded := RollRepair.exception p.acquiredTitleAfter p.retainedInterest p.possessedAfter
  let rows := match src with
    | "5029" => [regionalRow (p.taxSaleToStateControllerDeed || p.swampOrOverflow) "Exclude from this article.",
      parcelTest p.taxSaleToStateControllerDeed,parcelTest p.swampOrOverflow]
    | "5061" => [regionalRow land "Public land.",parcelTest p.possessionClaimUS,parcelTest p.unpaidFinalUS,parcelTest p.unpaidStatePurchase]
    | "5062" => [regionalRow (landAssessmentVoided p) "Board shall direct auditor to cancel assessment.",
      parcelTest p.verifiedOwnerApplication,parcelTest p.filedRegisterOrLandsCommissionNoTitleCertificate]
    | _ => [regionalRow (land && excluded) "Article excluded.",parcelTest p.acquiredTitleAfter,parcelTest p.retainedInterest,parcelTest p.possessedAfter]
  ⟨src,rows⟩
theorem possession_defeats_unpaid_sale (p : PublicLandPatent) :
    landAssessmentVoided {p with possessedAfter := true} = false := by
  unfold landAssessmentVoided
  exact RollRepair.no_cancel_in_possession _ _ _ _ _
end TaxLaw.StateProcedureLaw
