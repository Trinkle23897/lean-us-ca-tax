import TaxLaw.AssetPurchaseValue
import TaxLaw.StockAndAssetConsistency

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure TargetAcquisition where
  election : Election338
  prices : Option PriceOnPurchase := none
  assets : Option TargetProperties := none
  relatedSales : Option LinkedDisposals := none
  sellerFilesConsolidatedIncludingTarget : Bool := false
  combineAllOtherwiseSeparateTargetsOnDate : Bool := false
  ftcExceptionIncluding1248 : Bool := false
  deriving Repr, FromJson, ToJson
def transactionPrices (x : TargetAcquisition) : Option DeemedPrices := do
  let f ← decision338 x.election
  guard f.elected
  let t ← purchaseDay x.election
  let prices ← x.prices
  assetPrices t prices f.gainOnOldShares
def transactionBasis (x : TargetAcquisition) : Option Allocation338 := do
  let v ← transactionPrices x
  let assets ← x.assets
  distributePrice assets v
def purchaseFraction (x : Option Rat) : Finding :=
  let v := x.getD 0
  shareIf x.isSome v.num.natAbs v.den ++ instructionIf (x.isSome && v < 0) "Loss."
def purchaserAmounts (x : TargetAcquisition) : List Finding :=
  let e := x.election
  let d := decision338 e
  let sale := d.filter (·.elected)
  let day := if sale.isSome then purchaseDay e else none
  let r := transactionPrices x
  let a := transactionBasis x
  let gains := r.filter (fun _ => sale.any (·.gainOnOldShares))
  let old := day.map oldValue338
  let recent := day.map newValue338
  let outside := day.map (fun t => liveValue338 t-oldValue338 t)
  [instructionIf sale.isSome "Elect asset treatment of the qualified purchase." ++
     reviewIf (!verified338 e || (sale.isSome && a.isNone)) "Verify purchase history, election, proportional stock values and all asset classes.",
   optionalDate (sale.map (·.acquired)) ++ purchaseFraction (r.map (·.aggregateSale)) ++
     purchaseFraction (a.map (·.oldGainLoss)),
   optionalDate (sale.map (fun f => California.Statute.plusDays 1 f.acquired)) ++
     purchaseFraction (a.map (·.cashExcess)),
   purchaseFraction (r.map (fun v => v.grossedRecent+v.nonrecentBasis)),
   purchaseFraction (r.map (·.grossedRecent)),
   purchaseFraction (r.map (·.nonrecentBasis)),
   purchaseFraction (r.map (·.acquisitionBasis)) ++
     instructionIf sale.isSome "Include the respective old and new liabilities when taken into account.",
   purchaseFraction (gains.map (·.nonrecentGain)) ++
     instructionIf gains.isSome "Deemed sale of prior shares. Sum gains without losses.",
   purchaseFraction (gains.map (·.nonrecentBasis)),
   optionalAmount old,
   optionalAmount outside,
   purchaseFraction (r.map (·.beforeBuyerCosts)) ++
     instructionIf r.isSome "Add buyer acquisition costs after scaling. Subtract seller costs after scaling proceeds.",
   optionalAmount outside,
   optionalAmount recent,
   purchaseFraction (a.map (·.basis)) ++ purchaseFraction (r.map (·.hypotheticalAcquisition)) ++
     instructionIf a.isSome "Allocate by class and relative gross values. Test Reg. §1.338-6(c)(3) for prior shares.",
   optionalAmount (day.map liveValue338),
   optionalAmount recent ++ instructionIf day.isSome "Purchased within the period and held on the acquisition date.",
   optionalAmount old ++ instructionIf day.isSome "Other stock held by the purchaser on that date.",
   instructionIf true "Subsection (c) repealed in 1986."]

def electionAndConsistency (x : TargetAcquisition) : List Finding :=
  let e := x.election
  let d := decision338 e
  let r := x.relatedSales.bind (separateBasis338 e)
  let a := x.relatedSales.bind (fun s => s.items[s.selected]?)
  let tests := fun f => r.isSome && a.any f
  let connected := r.isSome && x.relatedSales.any (·.affiliateStockAcquisitionsInPeriod)
  [instructionIf d.isSome "Qualified stock purchase.",
   instructionIf d.isSome "Purchasing corporation.",
   instructionIf d.isSome "Corporate target.",
   instructionIf d.isSome "Purchase within twelve months of at least 80% of vote and value under §1504(a)(2)." ++
     instructionIf (verified338 e && (purchaseDay e).isNone) "No regular QSP.",
   optionalAmount (r.map (·.assetBasis)) ++
     instructionIf r.isSome "Reg. §1.338-8 implements asset consistency through basis. It imposes no automatic election." ++
     reviewIf (x.relatedSales.isSome && r.isNone) "Establish the consistency period, direct and indirect holdings and separate-asset facts.",
   optionalAmount (r.map (·.otherwiseCoveredValue)) ++
     instructionIf (r.any (·.carries)) "Carry the prior basis.",
   instructionIf (tests (·.ordinaryCourse)) "Ordinary-course exception.",
   instructionIf (tests (·.whollyReferenceBasis)) "Wholly reference-basis exception.",
   instructionIf (tests (fun b => b.on.stamp < 19820901)) "Before September 1, 1982.",
   optionalAmount (r.bind (·.basisForSubsequentStock)) ++
     instructionIf r.isSome "Test exceptions including the $250,000 pool, same arrangement and mitigation under Reg. §1.338-8(d).",
   instructionIf (r.isSome && d.isNone) "Apply the extended purchase period for consistency under Reg. §1.338-8(j).",
   instructionIf connected "Test consistency across target affiliates.",
   instructionIf connected "Reg. §1.338-8(a)(6) uses asset consistency where needed instead of extending an election.",
   instructionIf connected "A later target election is tested separately under the regulations.",
   optionalDate (d.map (·.due)) ++
     reviewIf ((purchaseDay e).isSome && d.isNone) "Verify Form 8023 due date and any foreign trigger.",
   optionalDate e.form8023 ++ optionalDate (d.bind (fun f => latestForeignNotice e f.acquired)) ++
     instructionIf (d.any (fun f => !f.elected) && e.form8023.isSome) "No effective election, including for an invalid joint filing.",
   instructionIf (d.any (·.elected)) "The Form 8023 election is irrevocable."]

def purchasedStockRules (x : TargetAcquisition) : List Finding :=
  let e := x.election
  let ok := verified338 e
  let d := decision338 e
  let source := (e.history.flatMap (·.stock)).filterMap buyerBlock
  let period := appliesOver e (x.relatedSales.getD
    {items := [],selected := 0,completeRegulatedArrangementsAffiliateAndConduitFindings := true})
  let test := fun f => ok && source.any f
  [instructionIf ok "Apply purchase, period, affiliated group and target definitions.",
   optionalDate (d.map (·.periodStart)) ++
     instructionIf (test relatedBuyout) "Date the related-company lots from first attribution without §318(a)(4).",
   optionalDate (d.map (·.acquired)),
   instructionIf (test purchased338) "Acquired by purchase.",
   instructionIf (test (fun s => !qualifyingBasis338 s)) "Exclude transferred or §1014(a) basis.",
   instructionIf (test (·.exchangeOrOtherExcludedRecognition)) "Exclude §§351,354,355,356 and prescribed transactions.",
   instructionIf (test related338) "Relationship tested without options after acquisition or the relevant series.",
   instructionIf (test (·.deemedFromParentElection)) "A new target's deemed purchase counts on its parent's acquisition date.",
   instructionIf (test relatedBuyout) "At least 50% by value of the related corporation acquired by purchase.",
   instructionIf (test (fun s => relatedBuyout s && s.sellerCompanyQSPWithElection)) "Set aside the reference-basis exclusion.",
   instructionIf (test (·.sellerCompanyQSPWithElection)) "Prior qualified purchase of related company.",
   instructionIf (test (·.sellerCompanyQSPWithElection)) "Election on that purchase.",
   instructionIf (test relatedBuyout) "Count attribution from the related company under modified §318.",
   instructionIf period.isSome "Compute the inclusive consistency period.",
   optionalDate (period.map (fun t => anniversaryBefore t.start 1)),
   optionalDate (period.map (·.start)) ++ optionalDate (period.map (·.acquired)),
   optionalDate (period.map (fun t => ISO.afterMonths t.acquired 12)),
   optionalDate (period.map (·.first)) ++ optionalDate (period.map (·.last)),
   instructionIf ok "Use §1504(a) without §1504(b) exclusions.",
   instructionIf ok "Test affiliation with the same common parent at any time in the period through the acquisition date.",
   instructionIf ok "Use the regulatory modifications of the target-affiliate exclusions.",
   instructionIf ok "Reg. §1.338-2(c)(18) includes foreign corporations and DISCs.",
   instructionIf ok "Reg. §1.338-4(a) includes the specified foreign, DISC and §1248(e) stock.",
   instructionIf true "Paragraph (h)(7) repealed in 1988.",
   instructionIf ok "Aggregate affiliated stock and asset acquisitions subject to regulatory exceptions."]

def deemedReturnRules (x : TargetAcquisition) : List Finding :=
  let e := x.election
  let d := decision338 e
  let made := d.any (·.elected)
  let joint := d.any (·.joint)
  let ordinary := d.any excludesFrom6655
  let group := joint && e.side == .consolidated
  let assets := transactionBasis x
  [instructionIf ordinary "Disaffiliate the old target for its deemed sale, subject to Reg. §1.338-10.",
   instructionIf joint "Joint election by the buyer and the selling side.",
   instructionIf group "Target belongs to the selling consolidated group.",
   purchaseFraction (if joint then assets.map (·.totalGain) else none),
   instructionIf joint "Replace the selling side's stock sale with the deemed asset sale and subsequent transfer. Test §§331 and 332." ++
     instructionIf group "Include the asset sale in the selling group.",
   instructionIf group "Use the consolidated group for the transaction period.",
   instructionIf group "Return includes target.",
   instructionIf group "The selling group files a consolidated return.",
   instructionIf (joint && !group) "Reg. §1.338(h)(10)-1 includes the qualifying domestic affiliate or all S shareholders.",
   instructionIf made "Old and new target report allocations on Form 8883.",
   purchaseFraction (assets.map (·.purchaseGoodwill)) ++ purchaseFraction (assets.map (·.saleGoodwill)),
   instructionIf made "Reallocate and furnish a supplemental Form 8883 for later adjustments.",
   instructionIf made "Provide the other prescribed information.",
   purchaseFraction ((transactionPrices x).map (·.aggregateSale)),
   instructionIf true "Paragraph (h)(12) repealed in 1986.",
   instructionIf ordinary "Exclude tax attributable to the deemed sale under §6655." ++
     instructionIf joint "Include deemed-sale tax when computing §6655 installments.",
   instructionIf true "Paragraph (h)(14) repealed in 2003.",
   instructionIf (ordinary && x.sellerFilesConsolidatedIncludingTarget && x.combineAllOtherwiseSeparateTargetsOnDate)
     "One deemed sale return may include all such targets from the same selling group, buyer and date.",
   instructionIf (made && !x.ftcExceptionIncluding1248) "Disregard §338 for foreign-tax-credit source and character." ++
     instructionIf (made && x.ftcExceptionIncluding1248) "Coordinate §1248 and regulatory exceptions.",
   instructionIf (verified338 e) "Apply implementing regulations.",
   instructionIf (verified338 e) "Test arrangements, conduits and stock or asset consistency.",
   instructionIf (verified338 e) "Apply foreign-shareholder and corporation coordination under Reg. §1.338-9."]

inductive PurchaseTopic where
  | target338 (x : TargetAcquisition)
  | choice244511 (x : Election338)
  deriving Repr, FromJson, ToJson
def purchasedCompanyPlan : PurchaseTopic → Plan Effect
  | .target338 x => ⟨"US:338",
      purchaserAmounts x ++ electionAndConsistency x ++ purchasedStockRules x ++ deemedReturnRules x⟩
  | .choice244511 x =>
    let d := decision338 x
    let f := californiaFollows338 x
    ⟨"24451.1",
     [instructionIf (f == some true) "Federal treatment binds Parts 10, 10.2 and 11." ++
        reviewIf (!verified338 x) "Verify acquisition, Form 8023 and the contract history.",
      instructionIf (f == some false) "No separate state election.",
      dateIf (d.any (fun u => u.acquired.stamp ≥ 20190701)) ⟨2019,7,1⟩,
      instructionIf (d.isSome && oldBindingContract x) "Continuously binding pre-effective-date contract. Determine any election under ordinary state procedures."]⟩
abbrev purchasedCompaniesRule := readPlan purchasedCompanyPlan
theorem purchasedCompanies_cases (k : String) (q : PurchaseTopic) (r : Judgments Effect) :
    resolve (purchasedCompaniesRule k) q = some r ↔ permits (purchasedCompaniesRule k) q r :=
  prescribed_effect _ _ _

def purchaseWithPriorLots (joint : Bool) : TargetAcquisition :=
  let e := {targetAfterRedemption with
    history := [priorShares],form8023 := some ⟨2026,9,15⟩,side := if joint then .consolidated else .ordinary,
    groupOrAffiliateOrSShareholdersSellRequiredInterest := true}
  {election := e,prices := some blocksCost,assets := some mixedAssetPurchase,
   sellerFilesConsolidatedIncludingTarget := true,combineAllOtherwiseSeparateTargetsOnDate := !joint}
def consistencyPurchase (n : Nat) : TargetAcquisition :=
  {election := assetWithoutForm,relatedSales := some (linkedInvestment n)}
end TaxLaw.CorporateEarningsLaw
