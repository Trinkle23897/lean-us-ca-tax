import TaxLaw.LiquidationProperty
import TaxLaw.StockDispositionElection

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def parcelOfEnding (x : EndingAssets) := (x.properties[x.index]?).getD windingSite
def receiptBasisRows (x : EndingAssets) : List Finding :=
  let r := postEnding x
  let a := parcelOfEnding x
  let b := r.bind (·.ownerBasis)
  let parent := b.isSome && r.any (·.parent)
  let imported := parent && a.untaxedBefore && a.taxableAfter
  [amountIf (b.isSome && !parent) a.value ++
     reviewIf r.isNone "Verify the recognition route, creditor basis, all assets and importation status.",
   amountIf parent (b.getD 0) ++
     instructionIf (parent && r.any (·.provisional)) "Provisional basis. Retest after the final distribution.",
   amountIf (parent && r.any (fun t => t.subsidiaryGain != 0)) a.value,
   amountIf imported ((r.map (·.aggregateImportLoss)).getD 0) ++
     amountIf (imported && r.any (fun t => t.aggregateImportLoss > 0)) (a.valueUnderReg13623.getD a.value) ++
     instructionIf imported "Pool only §362(e)(1)(B) property over the entire liquidation.",
   instructionIf parent "The corporate distributee must meet §332(b) ownership."]

def distributionRecognition (choice : Option EndingAssets) : List Finding :=
  let x := choice.getD (parcelToOwner 8000 windingSite)
  let p := x.owner.dates
  let r := choice.bind postEnding
  let a := parcelOfEnding x
  let f := parcelFacts p a
  let taxable := r.any (fun v => !v.shelter337)
  let distributed := taxable && !actualSale336 a
  let loss := taxable && f.basis > Reorg.saleValue f
  let barred := loss && distributed && Reorg.relatedLossBar f
  let reduced := loss && f.acquiredToRecognizeLossIncludingPresumption
  let planned := taxable && a.origin.isSome
  [balanceIf distributed ((r.map (·.subsidiaryGain)).getD 0) ++
     reviewIf (choice.isSome && !p.reorganizationInstead361 && r.isNone)
       "Establish applicable liquidation and recognition, liabilities, contributed basis and separate restrictions.",
   amountIf (r.isSome && !actualSale336 a) (Reorg.saleValue f),
   instructionIf (choice.isSome && p.reorganizationInstead361) "For plan distributions use §361(c)(4).",
   amountIf barred 0,
   instructionIf (barred && !a.proRata) "Non-pro-rata distribution to a §267 related person.",
   instructionIf (barred && f.contributedWithinFiveYearsOrLinkedBasis) "Disqualified property.",
   dateIf (distributed && a.origin.isSome) (anniversaryBefore a.on 5) ++
     instructionIf (distributed && f.contributedWithinFiveYearsOrLinkedBasis) "Contributed in the five-year period or linked basis.",
   amountIf reduced (a.basis-f.initialBuiltInLoss) ++
     balanceIf (taxable && actualSale336 a) ((r.map (·.subsidiaryGain)).getD 0),
   amountIf reduced ((a.origin.map (·.basisAfterAcquisition)).getD 0),
   amountIf reduced ((a.origin.map (·.marketThen)).getD 0),
   instructionIf reduced "Reduce basis for loss only, with a zero floor.",
   instructionIf planned "Check §351 and capital contributions.",
   instructionIf (planned && a.origin.any (·.principalPurpose)) "Principal purpose to recognize loss in connection with liquidation.",
   instructionIf (planned && a.origin.any (·.subsequentLinkedAsset)) "Apply the reference-basis rule.",
   dateIf planned (anniversaryBefore p.adopted 2) ++
     instructionIf (planned && a.origin.any (capturedLoss p)) "Acquired strictly after the two-year cutoff. Apply the presumption.",
   amountIf (reduced && a.approvedPriorYearInclusionInstead) ((r.map (·.planYearIncome)).getD 0),
   amountIf (r.isSome && ((x.another332Parent && a.paid == .equity && loss) || r.any (·.shelter337))) 0 ++
     instructionIf (loss && r.any (·.parent)) "For the parent, this §332 loss bar requires §337(a) or (b)(1)."]

def dispositionElectionRows (q : Option SaleElection336) : List Finding :=
  let r := q.bind made336
  let d := q.bind dispositionDate336
  let pool := (r.map (·.disallowedTotal)).getD (0,1)
  let asset := (r.map (·.disallowedSelected)).getD (0,1)
  [instructionIf d.isSome "A qualified stock disposition permits the regulatory election." ++
     reviewIf (q.any (fun v => !scheduled336 v)) "Verify qualifying sellers, rolling periods and allocation.",
   instructionIf d.isSome "Satisfies §1504(a)(2). Check consolidated or S shareholder aggregation.",
   optionalDate d ++ optionalDate (r.map (·.windowStart)) ++
     instructionIf (q.any (fun z => z.overlap338 && !z.dispositionFromTargetElection))
       "A §338 qualified purchase bars this election.",
   optionalDate (r.map (·.agreementDue)) ++
     instructionIf r.isSome "Deemed disposition of all assets replaces stock-level recognition under the election." ++
     instructionIf (r.any (·.deemedLiquidation)) "Follow with deemed liquidation under Reg. §1.336-2." ++
     instructionIf (r.any (fun v => !v.deemedLiquidation)) "Section 355(d) or (e) stock distribution. Apply the continuing-target rules." ++
     shareIf r.isSome pool.1 pool.2 ++ shareIf r.isSome asset.1 asset.2 ++
     reviewIf (d.isSome && r.isNone) "Check timely binding agreement, all parties, required statements and asset-level gains or losses."]

def upstreamIssuerRows (x : EndingAssets) : List Finding :=
  let r := postEnding x
  let a := parcelOfEnding x
  let v := parcelOwner x a
  let parent := r.any (·.parent) && !actualSale336 a
  let protectedHere := r.any (·.shelter337)
  let loan := parent && oldDebt337 a
  let exempt := parent && v.exemptOtherThan521
  let subject := protectedHere && exempt && a.exit.isSome
  [amountIf (protectedHere && a.paid == .equity) 0 ++
     reviewIf r.isNone "Confirm the parent, indebtedness at adoption, exempt use, and overrides.",
   instructionIf loan "Test satisfaction of parent debt.",
   instructionIf parent "In a §332 liquidation.",
   dateIf loan x.owner.dates.adopted,
   amountIf (protectedHere && loan) 0 ++
     balanceIf loan ((r.map (·.parentDebtGain)).getD 0) ++
     instructionIf loan "Apply liquidation treatment at the subsidiary. Reg. §1.332-7 separately recognizes parent creditor gain or loss.",
   instructionIf (exempt && !v.usedImmediatelyFor511) "Disapply §337(a),(b)(1). Test issuer recognition and recipient basis.",
   instructionIf (exempt && v.usedImmediatelyFor511) "Immediate use by a §511(a)(2) organization in a §511(a) taxable activity.",
   amountIf subject ((r.map (·.unrelatedIncomeOnExit)).getD 0) ++
     optionalDate (if subject then a.exit.map (·.firstDispositionOrCessation) else none) ++
     instructionIf (subject && a.exit.any (·.cessation)) "Deemed disposition on cessation. Cap UBTI inclusion at previously unrecognized gain.",
   instructionIf parent "Test §332(b) stock without consolidated-return regulations.",
   instructionIf r.isSome "Implement subtitle D of title VI of the Tax Reform Act of 1986.",
   instructionIf r.isSome "Check regulatory restrictions on avoidance through consolidated groups, reorganizations, RICs, REITs or exempt entities.",
   instructionIf parent "Coordinate foreign and shareholder rules including §§367(e)(2) and 897(d)." ++
     balanceIf (parent && a.overridingRecognition367e897OrOther) ((r.map (·.subsidiaryGain)).getD 0)]

inductive IssuerEnd where
  | distributes (x : EndingAssets)
  | disposesOfStock (x : SaleElection336)
  deriving Repr, FromJson, ToJson
def actualWindup : IssuerEnd → Option EndingAssets
  | .distributes x => some x
  | .disposesOfStock _ => none
def stockDisposition : IssuerEnd → Option SaleElection336
  | .distributes _ => none
  | .disposesOfStock x => some x
inductive LiquidationPropertyTopic where
  | receipt334 (x : EndingAssets)
  | realizes336 (x : IssuerEnd)
  | protects337 (x : EndingAssets)
  deriving Repr, ToJson, FromJson
def terminalPropertyPlan : LiquidationPropertyTopic → Plan Effect
  | .receipt334 x => ⟨"US:334",receiptBasisRows x⟩
  | .realizes336 x => ⟨"US:336",distributionRecognition (actualWindup x) ++ dispositionElectionRows (stockDisposition x)⟩
  | .protects337 x => ⟨"US:337",upstreamIssuerRows x⟩
abbrev endingPropertiesRule := readPlan terminalPropertyPlan
theorem endingProperties_cases (k : String) (q : LiquidationPropertyTopic) (r : Judgments Effect) :
    resolve (endingPropertiesRule k) q = some r ↔ permits (endingPropertiesRule k) q r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
