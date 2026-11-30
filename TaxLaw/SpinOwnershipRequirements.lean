import TaxLaw.SpinAcquisitionPlan

namespace TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (clause)

def reportedPower (yes : Bool) (n : Nat) :=
  instructionIf yes s!"Greater of total vote and value, {n} basis points."
def purchaseRows355 (x : ShiftAnalysis) (otherwise355 : Bool) : List Finding :=
  let day := x.distributed
  let valid := validShift x
  let active := otherwise355 && valid
  let clusters := x.purchasers
  let owner := fun side => highestBadOwnership day (clusters.filter fun c => c.distributor == side)
  let parcels := clusters.flatMap (·.blocks)
  let purchase := fun kind => valid && parcels.any (fun b => b.method == kind)
  let traced := fun k => valid && parcels.any (fun b => b.trace == k && countedPurchase day b)
  let rests := parcels.flatMap (·.diminishedRisk)
  let risk := fun r => instructionIf (valid && rests.any (fun p => p.reason == r))
  let carried := valid && parcels.any (fun b => match b.method with | .carryEarlier (some _) => true | _ => false)
  let inside := valid && parcels.any (fun p => p.entityInterestPurchase.isSome && (purchaseDate355 p).isSome)
  let tell := instructionIf valid
  -- (d)(1) through (4)
  [instructionIf (active && affectedD x) "Remove controlled shares and securities from qualified property.",
   reportedPower active (acquired355d x),reportedPower active (owner true),reportedPower active (owner false),
   tell "Examine disqualified blocks immediately after distribution.",
   reportedPower valid (owner true),reportedPower valid (owner false),
   instructionIf (traced .direct) "Stock acquired by purchase in the tested period.",
   instructionIf (traced .onDistributorShares || traced .onDistributorSecurities) "Stock traced to the interest on which it was distributed.",
   instructionIf (traced .onDistributorShares) "Distribution on purchased distributing-company stock.",
   instructionIf (traced .onDistributorSecurities) "Distribution on purchased distributing-company securities.",
   instructionIf (active && affectedD x) "At least half by vote or value in one issuer.",
  -- (d)(5)
   tell "Apply purchase and tracing rules.",
   instructionIf (purchase .newCost) "Cost acquisition.",
   instructionIf (purchase .inherited1014 || purchase (.carryEarlier none)) "No new purchase from inherited or carryover basis.",
   instructionIf (purchase .otherNonrecognition) "Ordinary §351, §354, §355 or §356 exchange excluded.",
   instructionIf (purchase .cash351 || purchase .marketable351 || purchase .transferorDebt351)
     "Count the specified §351 consideration.",
   instructionIf (purchase .cash351) "Cash or a cash item.",
   instructionIf (purchase .marketable351) "Marketable shares or securities.",
   instructionIf (purchase .transferorDebt351) "Transferor indebtedness.",
   instructionIf carried "Trace the previous purchase.",
   instructionIf carried "Acquired from an earlier purchaser.",
   instructionIf carried "Basis derives at least partly from that holder.",
   instructionIf carried "Carry the earlier purchase date.",
  -- (d)(6) through (9)
   instructionIf (valid && !rests.isEmpty) "Suspend the purchase clock for the union of diminished-risk periods.",
   instructionIf (valid && !rests.isEmpty) "Substantial direct or indirect reduction in risk.",
   risk .option "Option.",risk .shortSale "Short sale.",risk .specialStock "Special stock class.",
   risk .otherDevice "Other device or transaction.",
   instructionIf (valid && clusters.any (·.relatedPersonsCombined)) "Group related persons under §§267(b) and 707(b)(1).",
   instructionIf (valid && clusters.any (·.actsUnderPlan)) "Group persons acting under a common acquisition plan.",
   tell "Apply §318(a)(2) to stock and securities with a 10% corporate value threshold.",
   instructionIf inside "Trace an entity purchase.",
   instructionIf inside "Purchaser acquired an entity interest.",
   instructionIf inside "Holdings attributed from that entity.",
   instructionIf inside "Use the later purchase date.",
   tell "Apply the implementing regulations.",
   tell "Apply the anti-avoidance and distribution-purpose rules of Reg. §1.355-6.",
   instructionIf (purchase .regulatoryPurchase || parcels.any (·.removedByRegulation))
     "Apply the regulatory modification of purchase."]

def acquisitionRows355 (x : ShiftAnalysis) (otherwise355 : Bool) : List Finding :=
  let valid := validShift x
  let active := otherwise355 && valid
  let e := active && affectedE x
  let events := x.byIssuer.flatMap (·.acquisitions)
  let exempt := fun k => instructionIf (valid && events.any (fun a => a.form == k && !eligibleAcquisition355 a))
  let through := notificationLimit x
  let c := changeAfterPlan x
  let tell := instructionIf valid
  [instructionIf e "Disqualify controlled stock and securities in the applicable corporate distribution.",
   instructionIf e "Acquisition-plan rule applies.",
   instructionIf active "Distribution qualifies under §355 or related §356.",
   reportedPower valid c.partOfPlanAcquiredAfterExceptionsBP,
   reportedPower valid c.fourYearAcquisitionPresumptionBP,
   instructionIf (valid && x.allTogetherAfterPlan) "All corporations are in one affiliated group after completion.",
   instructionIf (active && affectedD x) "Subsection (d) governs.",
   tell "Exclude the specified acquisitions unless restored.",
   exempt .distributorAcquiresControlled "Distributor acquires controlled stock.",
   exempt .onDistributorStockOrSecurities "Controlled stock received on a distributing interest.",
   exempt .onPredecessorStockOrSecurities "Successor stock received on a predecessor interest.",
   exempt .noExistingPercentageFalls "Existing direct and indirect percentages preserved.",
   instructionIf (valid && events.any (·.alreadyHeldUnderPlan)) "Shares already held under the plan disable the statutory exclusions.",
   instructionIf (valid && events.any (fun a => a.form == .successorAcquiresAssets && eligibleAcquisition355 a))
     "Deem acquirer shareholders to buy stock of the corporation transferring the assets.",
   tell "Apply the special acquisition rules.",
   reportedPower valid (max c.partOfPlanAcquiredAfterExceptionsBP c.fourYearAcquisitionPresumptionBP),
   instructionIf (valid && x.inTitle11OrSimilarCase) "Exclude the distribution from paragraph (1).",
   tell "Combine related persons as in subsection (d)(7)(A).",
   tell "Apply §318(a)(2), generally without a corporate ownership threshold.",
   tell "Include predecessors and successors.",
   instructionIf e "Apply the special assessment period.",
   [clause (e ∧ through.isSome) False (.date (through.getD x.distributed)),
    clause (e ∧ through.isNone) False (.review "Establish the date of the taxpayer's notice to the Secretary.")],
   instructionIf e "Other assessment bars cannot shorten this minimum period.",
   tell "Apply implementing regulations.",
   tell "Test each controlled corporation.",
   tell "Combine distributions when required.",
   instructionIf (valid && events.any (fun a => a.regulatoryTimingOverride.isSome))
     "Account for the regulatory modification of the presumption period.",
   [clause (valid ∧ x.stockDistributionWithin1504a ∧ affectedE x) x.regulatoryReliefFrom355f
      (.instruction "Disallow §355 and related §356 for the intragroup distribution.")]]
end TaxLaw.CorporateEarningsLaw
