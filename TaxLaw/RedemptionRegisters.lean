import TaxLaw.CollectionAlternate
import TaxLaw.RightToPartition

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure DuplicateBill where
  ownerWrittenRequest : Bool
  verifiedBestKnowledge : Bool
  certifiedOwnershipInstrument : Bool
  knownNonownerTendered : Bool
  sameCurrentAssessment : Bool
  duplicate : Nat
  delinquent : Bool
  deriving Repr, ToJson, FromJson
def returnDuplicateToTenderer (p : DuplicateBill) :=
  p.ownerWrittenRequest && p.verifiedBestKnowledge && p.certifiedOwnershipInstrument && p.knownNonownerTendered &&
    p.sameCurrentAssessment && p.duplicate > 0 && !p.delinquent
def duplicateBillRows (src : String) (p : DuplicateBill) : Plan RegionalEffect :=
  let authorized := returnDuplicateToTenderer p
  ⟨src,[regionalRow authorized "Owner may direct refund to nonowner tenderer." ++ regionalAmount authorized p.duplicate,
    parcelTest p.ownerWrittenRequest,parcelTest p.verifiedBestKnowledge,parcelTest p.certifiedOwnershipInstrument,
    regionalRow (!p.delinquent) "Collector need not adjudicate ownership.",
    regionalRow p.delinquent "Delinquent payments excluded."]⟩
theorem delinquent_tender_excluded (x : DuplicateBill) (h : x.delinquent) :
    returnDuplicateToTenderer x = false := by simp [returnDuplicateToTenderer,h]
structure AbstractRoll where
  lienDate : Date
  resolution : Option Date
  assessorAuditorCollectorJointRequest : Bool
  effectiveDate : Option Date
  abstractCertifiedOn : Date
  continuouslyInUse : Bool
  currentYearDue : Nat
  penaltiesAndCosts : Nat
  allOriginalInformation : Bool
  priorBoardDestructionOrder : Bool
  originalCreated : Date
  certifiedPermanentSubstitute26205 : Bool
  retainedThrough : Date
  lienRemoved : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson
def abstractEligible (x : AbstractRoll) :=
  let d := x.resolution.getD x.lienDate
  let previous := Date.mk (if x.lienDate.month*100+x.lienDate.day > 801 then x.lienDate.year else x.lienDate.year-1) 8 1
  let ready := x.abstractCertifiedOn.valid && x.abstractCertifiedOn.stamp ≤ d.stamp && x.continuouslyInUse
  BillPayment.useAbstract (x.lienDate.valid && x.effectiveDate.all Date.valid &&
    paidByDate x.asOf x.resolution) ready (d.stamp ≤ previous.stamp)
    x.assessorAuditorCollectorJointRequest (x.effectiveDate.any Date.valid)
def abstractRollRows (src : String) (x : AbstractRoll) : Plan RegionalEffect :=
  let ok := abstractEligible x
  let first := x.effectiveDate.getD (x.resolution.getD x.lienDate)
  let now := ok && paidByDate x.asOf (some first)
  let retain := Procedure.months x.originalCreated 144
  let approved := x.allOriginalInformation && x.priorBoardDestructionOrder && paidByDate x.asOf (some x.abstractCertifiedOn) &&
    x.certifiedPermanentSubstitute26205 && paidByDate x.asOf (some x.originalCreated) &&
    x.retainedThrough.valid && x.retainedThrough.stamp ≥ retain.stamp
  match src with
  | "2852" => ⟨src,[regionalRow ok "May adopt alternate procedure." ++ startsOn ok first,
    regionalRow now "Annually enter all unpaid secured items in abstract under Part 7, Chapter 4."]⟩
  | "2855" => ⟨src,[dueOn now ⟨x.currentYearDue,6,1⟩,
      regionalRow now "Auditor computes and enters delinquent penalties and costs on secured roll." ++ regionalAmount now x.penaltiesAndCosts,
      regionalRow now "Charge collector." ++ regionalAmount now x.penaltiesAndCosts,regionalRow now "Deliver certified roll."]⟩
  | _ => ⟨src,[regionalRow approved "Custodian may destroy covered rolls. Retain substitute for twelve years from creation." ++
      dueOn approved retain ++ regionalRow (approved && x.asOf.stamp > retain.stamp) "May destroy retained substitute.",
    regionalRow true "Retain §4373 abstract or photograph at least two years past lien removal." ++
      dueOn (x.lienRemoved.any Date.valid) (Procedure.months (x.lienRemoved.getD x.asOf) 24)]⟩
def alternativeAssessment : AbstractRoll :=
  ⟨⟨2024,1,1⟩,some ⟨2023,8,1⟩,false,none,⟨2023,7,1⟩,true,2025,17000,true,true,⟨2015,8,3⟩,true,
    ⟨2027,8,3⟩,some ⟨2025,6,4⟩,⟨2025,6,5⟩⟩
structure RedemptionCertificate where
  redeemed : Date
  redemptionFinal : Bool
  missingCurrentRoll : Bool
  publicAcquisitionOtherThanTaxDeed : Bool
  assessorValue : Nat
  ratePPM : Nat
  currentPenalties : Nat
  currentCosts : Nat
  requested : Bool
  controllerApprovedForm : Bool
  extendedOnPaper : Bool
  assessorOrAuditorRequest : Bool
  installment : Bool
  totalValue : Nat
  separatelyRedeemedValue : Option Nat
  amount : Nat
  deriving Repr, ToJson, FromJson
def redemptionCertificateRows (src : String) (p : RedemptionCertificate) : Plan RegionalEffect :=
  let done := p.redemptionFinal && p.redeemed.valid
  let required := done && p.requested
  let showField := regionalRow required
  let value := p.separatelyRedeemedValue.getD 0
  let part := done && p.separatelyRedeemedValue.isSome
  let active := p.missingCurrentRoll && !p.publicAcquisitionOtherThanTaxDeed
  let tax := parcelTaxRate p.assessorValue p.ratePPM + p.currentPenalties
  let rows := match src with
  | "4104" => [regionalRow active "Collector may choose either method.",
    regionalRow active "Require current charges as if on roll." ++ measured active tax,
    regionalRow active "Assessor basis, including costs, with redemption." ++ measured active (tax+p.currentCosts),
    regionalRow (p.missingCurrentRoll && !active) "Excluded public acquisition."]
  | "4105.2" => [showField "Issue controller-approved certificate." ++
      seek (required && !p.controllerApprovedForm) "Check form approval.",
    showField "Year of default.",showField "Property description.",showField "Amounts to pay." ++ regionalAmount required p.amount,
    showField "Payer's name.",showField "Redemption date.",
    regionalRow (done && !p.extendedOnPaper) "Store all extended entries for intelligible ready public access."]
  | "4106" => [showField "Deliver certificates with money. Receipt each.",showField "One to payer, one retained.",
    regionalRow (done && p.assessorOrAuditorRequest) "Make an additional copy."]
  | "4109" => [regionalRow done "Note redemption and date opposite description on margin of every delinquent roll.",
    regionalRow part "Include partial-redemption entries." ++ seek (part && value > p.totalValue) "Verify valuation.",
    regionalRow part "Describe redeemed parcel.",regionalAmount part value,
    regionalAmount (part && value ≤ p.totalValue) (p.totalValue-value)]
  | _ => [regionalRow p.installment "May refer from delinquent roll or abstract to supplemental record.",
    regionalRow p.installment "Show payer, description, payment, delinquent years and any certificate number." ++
      regionalAmount p.installment p.amount]
  ⟨src,rows⟩
def partitionCertificate : RedemptionCertificate :=
  ⟨⟨2025,8,3⟩,true,true,false,9000000,10000,9000,1000,true,true,false,true,true,12000000,some 9000000,300000⟩
structure CollectionAudit where
  monthlyClose : Date
  previousAnnualAccounting : Date
  previousAudit : Date
  asOf : Date
  charges : Nat
  properlyAccountedReceipts : Nat
  deriving Repr, ToJson, FromJson
def collectionAuditRows (src : String) (p : CollectionAudit) : Plan RegionalEffect :=
  let ok := p.previousAnnualAccounting.valid && p.monthlyClose.valid
  let annual := Procedure.months p.previousAnnualAccounting 12
  let monthly := Procedure.months p.monthlyClose 6
  let paused := withinProgram ⟨1993,7,1⟩ ⟨1994,6,30⟩ p.asOf
  if src == "4108" then ⟨src,[
    regionalRow true "At least annually on auditor-approved dates account for preceding month's receipts and file same-day sworn payment statement." ++
      dueOn ok annual,
    regionalRow true "File sworn itemized accounts by fund and district on approved dates. Observe both filing limits." ++
      dueOn ok monthly ++ dueOn ok annual,
    regionalRow true "Reduce collector's outstanding charges." ++
      regionalAmount (p.charges ≥ p.properlyAccountedReceipts) (p.charges-p.properlyAccountedReceipts)]⟩
  else ⟨src,[regionalRow (!paused) "Audit collector records and accounts at least every three years." ++
    dueOn (p.previousAudit.valid && !paused) (Procedure.months p.previousAudit 36),
    regionalRow paused "Suspended through June 1994."]⟩
def lastCountyAccount : CollectionAudit :=
  ⟨⟨2025,10,31⟩,⟨2025,1,31⟩,⟨2024,7,31⟩,⟨2025,11,1⟩,158800,50000⟩
end TaxLaw.StateProcedureLaw
