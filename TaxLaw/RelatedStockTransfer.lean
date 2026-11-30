import TaxLaw.RelatedBuyerProfits

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def acquisitionRows304 (x : RelatedAcquisition) : List Finding :=
  let who := saleParties x
  let r := relatedSplit false x
  let c := relatedParties x.parties
  let ready := ready304Parties x.parties
  let fromBuyer := who == some .acquirer
  let sub := who == some .issuer
  [instructionIf fromBuyer "Common control. Treat the property as a buyer redemption." ++
     instructionIf (ready && who.isNone) "Neither §304(a) relationship applies." ++
     reviewIf (!ready || (who.isSome && r.isNone))
       "Verify property, all control paths, issuer tests, adjustments, earnings and foreign exposure.",
   instructionIf (ready && Sections.common c) "The transferor group controls both companies.",
   amountIf fromBuyer (salePrice304 x),
   instructionIf (fromBuyer && r.any (fun v => v.exchange303+v.exchange302 < v.propertyAmount))
     "To the §301 extent, deem a §351(a) contribution for buyer shares followed by redemption.",
   instructionIf sub "The subsidiary rule takes priority.",
   amountIf sub (salePrice304 x),
   instructionIf sub "Issuer controls the buyer.",
   instructionIf sub "Treat as issuer redemption.",
   optionalAmount (r.map (·.exchange302)) ++ optionalAmount (r.map (·.exchange303)) ++
     instructionIf who.isSome "Test issuer stock. Disregard the §318(a)(2)(C) and (3)(C) 50% floors.",
   optionalAmount (r.map (·.residual301)) ++
     instructionIf r.isSome "Apply buyer earnings first, then issuer earnings. Test basis against the residual.",
   optionalAmount (r.map (·.buyerDividend)),optionalAmount (r.map (·.issuerDividend))]
def propertyExclusions304 (x : RelatedAcquisition) : List Finding :=
  let on := x.issuerShares.on
  let p := x.price
  let ok := (saleParties x).isSome && relatedPriceValid on p
  let loans := p.debts.filter (·.under351)
  let owed := fun pred => amountIf (ok && loans.any pred) (((loans.filter pred).map (·.dollars)).sum)
  let b := p.bank.map (bankCriteria on p)
  let bank := ok && b.isSome
  [instructionIf ok "For covered property §304 governs over the §351 portions of §§351,357 and 358.",
   owed Sections.carvedDebt,owed (·.assumed),owed (·.encumbersShares),
   owed (·.initiallyAcquiredTheShares),
   owed (·.immediateLenderIsSuccessorByRefinancingRenewalOrExtension),
   instructionIf (ok && !loans.isEmpty) "Test the person from whom the shares were originally acquired.",
   owed (·.originatorShareSellerNo318ExceptOptions),owed (·.sellerSatisfiesFamilyWaiversAsToBoth),
   instructionIf (bank && b.any Sections.reliefTransaction) "Qualifying bank holding company formation.",
   instructionIf (bank && b.any (·.plannedControlTransferToQualifyingBHCInTwoYears))
     "Transfer of bank control within two years under the plan.",
   instructionIf (bank && b.any (·.incidentDistributionApartFromExcludedDebt))
     "Distribution of other property incident to formation.",
   instructionIf (bank && b.any (fun h => !Payout.control304 h.recipientsVoteValue))
     "Recipients lack control collectively.",
   amountIf bank (carvedSecurities on p),
   instructionIf bank "Apply the statutory BHC and minority definitions.",
   instructionIf (bank && b.any (fun h => h.individualValueBP < 1000))
     "This recipient holds less than 10% by value including modified attribution.",
   instructionIf bank "Bank Holding Company Act §2(a)."]
def distributions304 (x : RelatedAcquisition) : List Finding :=
  let r := relatedSplit false x
  let group := (saleParties x).isSome && x.affiliate1504aTransfer
  let foreign := r.isSome && x.foreignBuyer
  let parts := x.profits.buyerEarnings
  let slices := exposure304 x
  let selected := fun f => amountIf foreign (((parts.filter f).map (·.amount)).sum)
  [instructionIf group "Make appropriate intragroup adjustments.",
   instructionIf group "Adjust intragroup stock basis.",
   instructionIf group "Adjust each affected member's earnings and profits.",
   reviewIf (group && !x.buyerAndIssuerAdjustmentsEstablished) "Establish amounts needed to give effect to §304.",
   instructionIf group "Apply the group and intragroup definitions.",
   instructionIf group "Use §1504(a).",
   instructionIf group "Identify stock within the group.",
   instructionIf group "Issuer must be a member.",
   instructionIf group "Another member must hold the stock.",
   amountIf foreign (availableBuyer x),
   selected (·.attributableToStockHeld958a),selected (·.usHolder951b),selected (·.sellerOrRelated267b707b),
   selected (·.earnedWhileHeldAndCFC),
   amountIf foreign (aggregateTest slices) ++ amountIf foreign (aggregateTest (slices.filter neitherCovered)) ++
     instructionIf (r.any (·.disallowForeignBuyerProfits))
       "More than half of the hypothetical buyer dividends escape both tests. Exclude buyer E&P.",
   amountIf foreign (aggregateTest (slices.filter (·.subjectToChapter1))),
   amountIf foreign (aggregateTest (slices.filter (·.cfcEarningsUnderReg13047))),
   instructionIf foreign "Reg. §1.304-7 excludes issuer earnings, specified downward attribution and avoidance arrangements.",
   instructionIf (x.foreignBuyer || x.foreignIssuer) "Prevent double inclusions. Adjust §§959 and 961 as prescribed."]
def controlRows304 (x : RelatedAcquisition) : List Finding :=
  let ok := ready304Parties x.parties
  let c := relatedParties x.parties
  let common := ok && Sections.common c
  [instructionIf ok "At least half the vote or value establishes control, including qualifying tier chains.",
   instructionIf common "Test transferor control of the issuer before and the buyer after.",
   instructionIf common "Count buyer shares obtained in the transfer.",
   instructionIf (common && x.parties.multipleTransferors)
     "For (c)(2)(B), include transferors retaining or acquiring a buyer proprietary interest under Reg. §1.304-5.",
   instructionIf ok "Attribute under §318 for control.",
   instructionIf ok "Use special corporate thresholds.",
   instructionIf ok "From a corporation use the 5% floor.",
   instructionIf ok "Modify attribution into a corporation.",
   instructionIf ok "Apply the 5% entry threshold.",
   instructionIf ok "For owners at 5% to below 50%, attribute proportionately and exclude stock of that corporation."]
inductive RelatedStockTopic where
  | relationship304 (acquisition : RelatedAcquisition)
  | foreign24454 (acquisition : RelatedAcquisition)
  deriving Repr, FromJson, ToJson
def relatedStockPlan : RelatedStockTopic → Plan Effect
  | .relationship304 a => ⟨"US:304",
      acquisitionRows304 a ++ propertyExclusions304 a ++ distributions304 a ++ controlRows304 a⟩
  | .foreign24454 a =>
    let on := a.issuerShares.on
    let cut := on.valid && on.stamp ≥ 20150101 && a.foreignBuyer
    let r := relatedSplit true a
    ⟨"24454",[instructionIf cut "Apply §304(b)(5)(B) to the foreign buyer." ++
        amountIf (cut && r.any (·.disallowForeignBuyerProfits)) 0 ++
        optionalAmount (r.map (·.buyerDividend)) ++ optionalAmount (r.map (·.issuerDividend)) ++
        reviewIf (cut && r.isNone) "Verify state adjustments and acquirer-only taxable exposure."]⟩
abbrev relatedCompaniesRule := readPlan relatedStockPlan
theorem relatedCompanies_cases (k : String) (q : RelatedStockTopic) (s : Judgments Effect) :
    resolve (relatedCompaniesRule k) q = some s ↔ permits (relatedCompaniesRule k) q s :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
