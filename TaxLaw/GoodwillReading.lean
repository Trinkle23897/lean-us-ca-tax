import TaxLaw.AcquiredIntangibles

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def intangibleClassification (q : IntangibleLot) (value : Option AmortizationBalance) : CreditRows :=
  let ok := value.isSome
  let d := described197 q.right
  let e := exclusion197 q.acquiredBusinessAssets q.right
  let included := coveredRight q
  let hit := fun (i : Nat) => [note (included && i == d) "Included class of intangible under §197(d)"]
  let outside := fun (i : Nat) => [note (i == e) "Excluded class under §197(e)"]
  let basis := (value.map (fun v => v.newEligible+v.carriedEligible)).getD 0
  let active := q.activityBegan.any (·.year ≤ 2025)
  [[money ok ((value.map (·.regular2025)).getD 0),countWhen (ok && basis > 0) 180,
    requireReview (!ok) "Verify acquisition, basis layers, retained property and sale character"],
   [note (basis > 0) "Exclusive amortization method for eligible basis"],
   [money ok ((value.map (·.excludedFrom197)).getD 0)],
   [money ok basis],[clause (timely197 q) False (.date q.acquired)],
   [clause active False (.date (q.activityBegan.getD q.acquired))],
   [note (selfCreatedBar q) "Exclude taxpayer-created intangibles outside acquisition exception"],
   [note (22 ≤ d && d ≤ 24) "Governmental rights, qualifying covenants and franchises escape self-creation bar"],
   [note q.createdByTaxpayer "Taxpayer created the intangible"],
   [note q.acquiredBusinessAssets "Acquisition of a trade or business or a substantial portion"],
   [note (churns q.right q.churning) "Apply anti-churning basis restrictions"],
   [countWhen included d],[note included "Passes description and exclusion provisions"],
   hit 13,hit 14,[note (included && 16 ≤ d && d ≤ 21) "Business intangible or similar item"]] ++
  (List.range 9).map (fun i => hit (i+16)) ++
  [[note (included && d == 19) "Customer-based value"],
   [note (q.right == .market) "Market composition"],
   [note (q.right == .share) "Market share"],
   [note (q.right == .customerRelations) "Future goods or services relationships"],
   [note (q.right == .depositBase) "Financial institution deposit base"],
   [note (q.right == .supplier) "Future supplier relationship"],
   [countWhen (e > 0) e],
   [note (e == 33 || e == 34) "Ownership or financial contract interest"],
   outside 33,outside 34,outside 35,[note (e == 37 || e == 38) "Excluded software"],
   outside 37,outside 38,
   [note (q.right == .nonincidentalDatabase) "Exclude a nonpublic or nonincidental database from the software definition"],
   [note (!q.acquiredBusinessAssets) "Separately acquired interests tested under paragraph (4)"],
   outside 41,outside 42,outside 43,[note (e == 45 || e == 46) "Regulated fixed-term or production right"],
   outside 45,outside 46,[note (e == 48 || e == 49) "Existing lease or indebtedness"],outside 48,outside 49,outside 50,outside 51]

def transferAndLoss197 (q : IntangibleLot) (value : Option AmortizationBalance) : CreditRows :=
  let a := value.getD ⟨0,0,0,0,0,0,0,0,[],0⟩
  let p := q.predecessor
  let consolidated := p.any (·.consolidatedTransfer)
  let d := businessRetirement q
  let hold := a.deferredLoss > 0
  let transferred := p.any preservesBasisSchedule
  let agreement := q.right == .acquisitionCovenant
  let c := q.churning
  let restricted := churns q.right c
  let gain := electedGainLimit c
  let relief := restricted && gain.isSome && !c.principalPurposeAvoidance
  let total := remainingCapital q
  let reinsured := q.capitalized848 > 0
  [[money (value.isSome && d.isSome) a.unrecoveredAtStop,money (value.isSome && d.isSome) a.lossReleased],
   [money hold a.deferredLoss],
   [money hold a.retainedBasisIncreases.sum,money hold a.relatedOnlyRecovery,
    note hold "Increase this taxpayer's retained bases proportionately. If only group retains, recover over the remaining period or on final disposition"],
   [note (agreement && q.dispositionOrWorthlessness.isSome && d.isNone) "Continue covenant until disposal of entire associated interest"],
   [note (d.any (·.retainedGroupAssets)) "Include retained interests under §41(f)(1) common control"],
   [money transferred a.carriedEligible,note transferred "Continue transferor status through carryover basis"],
   [money transferred a.newEligible,note transferred "Analyze excess as a fresh acquisition"],
   [countWhen (transferred && !consolidated) ((p.map (·.nonrecognitionSection)).getD 0)],
   [note consolidated "Intragroup consolidated return transfer"],
   [money agreement total,note agreement "Capitalize covenant payments"],
   [note (q.right == .franchiseOrMark) "Apply §1253(b)(1) franchise definition"],
   [money q.renewalOnly total,note q.renewalOnly "New recovery period for renewal costs alone"],
   [money (q.current1253d1 > 0) q.current1253d1],
   [money reinsured total],[money reinsured q.basis],[money reinsured q.capitalized848],
   [note reinsured "Separate §848 capitalization"],
   [note (q.right == .tangibleLeaseOrSublease) "Sublease follows underlying lease treatment"],
   [note (a.newEligible+a.carriedEligible > 0) "Depreciable character under §167"],
   [money (q.costOfOtherProperty > 0) q.costOfOtherProperty],
   [note true "Determine anti-churning separately for acquisition basis"],
   [money restricted a.excludedFrom197],
   [note c.taxpayerOrRelatedUsed "Taxpayer or related person held or used asset in transition period"],
   [note c.boughtFromHolderSameUser "Earlier holder sold with continuity of user"],
   [note c.useGrantedToEarlierHolderOrRelated "Right granted to historical holder or related person"],
   [note c.boughtFromHolderSameUser "Apply regulatory continuity-of-use test"],
   [note relief "Special gain election permits partial basis"],
   [note (c.appliesOnlyWith20Percent && !c.boughtFromHolderSameUser && !c.relatedUnder267or707 && !c.commonControl41)
     "Restriction attributable solely to substituted ownership threshold"],
   [requireReview (c.electedRecognizedGain.isSome && gain.isNone) "Validate gain election, highest tax and incremental payment"],
   [money relief (gain.getD 0)],
   [rateWhen relief c.highestApplicableBps,money relief c.electedAdditionalTax],
   [money relief a.newEligible,money relief a.excludedFrom197],
   [note restricted "Related person and common-control tests"],
   [note (c.relatedUnder267or707 || c.commonControl41 || c.appliesOnlyWith20Percent) "Related person"],
   [note (c.relatedUnder267or707 || c.appliesOnlyWith20Percent) "Apply §§267(b), 707(b)(1) relationships"],
   [note c.commonControl41 "§41(f) common control"],[rateWhen restricted 2000],
   [note restricted "Check relationship immediately before and after acquisition"],
   [note c.inherited1014 "§1014(a) acquisition excepted from historical bar"],
   [note c.partnerBasisAdjustment "Determine §§732, 734, 743 increase at partner level with proportionate ownership and use"],
   [note c.principalPurposeAvoidance "Acquisition-purpose bar"],
   [countWhen (q.taxExemptUseLeaseMonths > 0) (intangibleTerm q),
    note (q.taxExemptUseLeaseMonths > 0) "Recovery period in quarter-months including 125% lease minimum"],
   [note true "Apply transfer, contingent cost and anti-avoidance regulations"]]

inductive GoodwillQuestion where
  | intangibleBasis (lot : IntangibleLot)
  deriving Repr, ToJson, FromJson

def goodwillPlan : GoodwillQuestion → Plan CreditEffect
  | .intangibleBasis q =>
      let value := amortizeBusinessRight q
      ⟨"US:197",intangibleClassification q value ++ transferAndLoss197 q value⟩

abbrev acquiredRightsRule := readPlan goodwillPlan
theorem acquiredRights_cases (k : String) (x : GoodwillQuestion) (v : Judgments CreditEffect) :
    resolve (acquiredRightsRule k) x = some v ↔ permits (acquiredRightsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
