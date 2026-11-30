import TaxLaw.RetailWrittenOffAccounts
import TaxLaw.ConditionalSupportServices

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)
open California.Statute (plusDays)

inductive CareWork where
  | domestic | heavyCleaning | walking | hygiene | dressing | prosthetics | elimination | repositioningOrSkinCare
  | feeding | respiration | selfMedication | necessaryAccompaniment | yardHazards | supervision | reductionTeaching
  | paramedicalForIndependentLiving | other
  deriving Repr, ToJson, FromJson
def careService : CareWork → Permits.Services
  | .domestic => .domestic
  | .heavyCleaning => .cleaning
  | .necessaryAccompaniment => .accompaniment
  | .yardHazards => .yard
  | .supervision => .supervision
  | .reductionTeaching => .teachReduction
  | .paramedicalForIndependentLiving => .qualifiedParamedical
  | .other => .other
  | .walking | .hygiene | .dressing | .prosthetics | .elimination | .repositioningOrSkinCare
    | .feeding | .respiration | .selfMedication => .personalCareListed

structure CareArrangement where
  authorization : Option Permits.Authorization
  furnished : Date
  collection : Date
  inCalifornia : Bool
  recipientIndividual : Bool
  stateDSSOverseesAndSells : Bool
  countyOrAuthorityOrConsortium12301_6 : Bool
  homemakers12302 : Bool
  nongovernmentalContract12301_6or12302 : Bool
  nongovernmentalArrangesSale : Bool
  arrangerOffersAll : Bool
  workerUnderArrangerDirection : Bool
  workerAuthorizedAllAndMakesRetailSale : Bool
  work : CareWork
  considerationIncludingKind : Nat
  supplement12306_6 : Nat
  articleOnePPM : Nat
  constitution35PPM : Nat
  deriving Repr, ToJson, FromJson
def countyCareSeller (p : CareArrangement) :=
  p.countyOrAuthorityOrConsortium12301_6 && ((p.homemakers12302 && !p.stateDSSOverseesAndSells) ||
    p.nongovernmentalContract12301_6or12302)
def careLedger (p : CareArrangement) : Permits.Support :=
  let seller := if p.nongovernmentalArrangesSale then Permits.Organizer.nongovernment
    else if p.stateDSSOverseesAndSells then .stateDSS else if countyCareSeller p then .publicOrNonprofitCounty else .notSeller
  ⟨p.authorization,p.furnished,seller,p.arrangerOffersAll,p.workerAuthorizedAllAndMakesRetailSale,
    p.inCalifornia && p.recipientIndividual && p.considerationIncludingKind > 0,careService p.work,
    p.considerationIncludingKind,p.supplement12306_6,p.articleOnePPM + p.constitution35PPM⟩
def careCollectible (p : CareArrangement) :=
  let s := careLedger p
  (providerTax s).isSome && isSupply s && p.collection.valid && p.collection.stamp ≥ s.d.stamp &&
    p.authorization.any (fun a => Permits.active a s.d && Permits.collectible a p.collection)
def careRows (src : String) (p : CareArrangement) : Plan RegionalEffect :=
  let s := careLedger p
  let a := p.authorization.filter validApproval
  let onDay := p.furnished.valid && a.any (fun j => Permits.active j p.furnished)
  let supply := isSupply s
  let taxable := onDay && supply
  let parties := Permits.parties s
  let retail := p.recipientIndividual && s.service != .other && p.considerationIncludingKind > 0 &&
    (parties.1 || parties.2)
  let item := fun k => regionalRow (retail && s.service == k) "Included support service."
  let row := regionalRow
  let start := a.map (fun t => Procedure.later ⟨2012,1,1⟩ (some t.implementation))
  let stop := a.bind Permits.ihssEnd
  let ruling := a.bind (·.specifiedFinalAdverseDecision)
  if src == "6150" then
    ⟨src,[row true "Article-specific support-service definitions.",row p.countyOrAuthorityOrConsortium12301_6 "County.",
      regionalAmount (retail && s.supplement12306_6Cents ≤ s.considerationCashPlusKindCents) (Permits.receipts s) ++
        row retail "Exclude supplementary payments. Include in-kind consideration without expense deduction.",
      item .personalCareListed,
      row (retail && p.workerAuthorizedAllAndMakesRetailSale && !(parties.1 && p.workerUnderArrangerDirection))
        "Individual provider as to own retail sale.",
      row (retail && parties.1) "Arranger is provider." ++
        row (retail && parties.1 && p.workerUnderArrangerDirection) "Directed worker excluded.",
      row (p.recipientIndividual && s.service != .other) "Recipient.",row retail "Retail sale.",
      row (p.considerationIncludingKind > 0 && s.service != .other && (parties.1 || parties.2)) "Sale for consideration.",
      row p.stateDSSOverseesAndSells "Social Services seller." ++ row (countyCareSeller p) "County seller." ++
        row p.nongovernmentalArrangesSale "Nongovernmental arranger included regardless of location.",
      row retail "Provider furnishes listed support services.",
      item .domestic,item .cleaning,item .personalCareListed,item .accompaniment,item .yard,item .supervision,
      item .teachReduction,item .qualifiedParamedical]⟩
  else if src == "6151" then
    let result := providerTax s
    ⟨src,[startsOn start.isSome (start.getD p.furnished) ++ row taxable "Extend tax to providers' in-state retail sales." ++
        regionalAmount (taxable && result.isSome) ((result.map (·.taxCentsIfApproved)).getD 0) ++
        seek result.isNone "Verify approval, operative dates and receipts.",
      rateOn (taxable && result.isSome) s.article1PlusConstitutionPPM (Permits.receipts s),
      row (careCollectible p) "Collection authorized on stated collection date." ++
        row (p.collection.valid && a.any (fun j => p.collection.stamp < j.received.stamp)) "Collection barred pending receipt."]⟩
  else
    ⟨src,[row a.isSome "Federal Medicaid approval granted." ++ seek a.isNone "Article requires Medicaid approval.",
      row a.isSome "Health Care Services director notifies BOE and legislative fiscal and policy committees." ++
        dueOn a.isSome (plusDays 10 ((a.map (·.granted)).getD p.furnished)),
      row ruling.isSome "Finance notifies board of final appellate or state Supreme Court decision classifying IHSS revenues." ++
        dueOn ruling.isSome (plusDays 10 (ruling.getD p.furnished)) ++
        row stop.isSome "Article inoperative from this date." ++ startsOn stop.isSome (stop.getD p.furnished)]⟩
def careIfApproved : CareArrangement :=
  ⟨some hypotheticalApproval,⟨2025,3,8⟩,⟨2025,3,9⟩,true,true,false,false,false,false,true,true,true,true,
    .selfMedication,110000,10000,55000,5000⟩
theorem collection_after_approval_receipt :
    (providerTax (careLedger careIfApproved)).map (·.taxCentsIfApproved) = some 6000 ∧
    careCollectible careIfApproved = true ∧
    careCollectible {careIfApproved with collection := ⟨2025,3,8⟩} = false ∧
    careCollectible {careIfApproved with authorization := none} = false ∧
    Permits.ihssEnd hypotheticalApproval = some ⟨2025,10,1⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
