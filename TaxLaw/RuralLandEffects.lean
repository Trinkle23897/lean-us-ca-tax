import TaxLaw.RuralTaxRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession

def optionalDollars (on : Bool) (n : Option Nat) : EstimateLine :=
  baseLine (on && n.isSome) (n.getD 0)
def farmRate (on : Bool) (n d : Nat) : EstimateLine :=
  [clause (on && d > 0) False (.rate n d)]

def specialAtDeath (x : RuralEstate) : List EstimateLine :=
  let h := x.history
  let f := ruralBase x
  let death := x.death
  let active := certifiedFacts x && farmEligible f
  let use := x.useAtDeathByFamily
  let shift := fullParticipation h < 60 && (earlierOnset h).isSome
  let limit := specialLimit death.year x.increaseOver1997
  let adjustment := x.increaseOver1997.getD (0,0)
  let period := participationUsed h
  let prior := h.eligibleSurvivingSpouseIgnoringPriorDesignationOrElection
  let reduced := (ruralReduction x).map (fun n => f.grossFMV-n)
  [taxLine f.usCitizenOrDomiciledElectingWithAgreement "Apply §2032A if the real property also qualifies.",
   taxLine x.domesticDecedent "Citizen or resident at death.",
   taxLine (electedUse x.agreement) "Executor elected with the required agreement.",
   optionalDollars active reduced ++ missingEstimate reduced.isNone "Verify ownership, periods, liens, appraisals and year.",
   optionalDollars active (ruralReduction x),
   optionalDollars (death.year > 1998) limit,
   baseLine true 750000,
   farmRate (death.year > 1998 && adjustment.2 > 0) adjustment.1 adjustment.2,
   optionalDollars (death.year > 1998) limit,
   taxLine active "Qualified real property in the United States passes to a qualified heir.",
   baseLine (f.adjustedGross > 0 && 2*f.allRelevantAdjustedBusiness ≥ f.adjustedGross) f.allRelevantAdjustedBusiness,
   taxLine (goodUse x) "Family business or farming use at death.",
   taxLine (qualifiesAsHeir x) "Property passed from the decedent to a qualified heir.",
   baseLine (f.adjustedGross > 0 && 4*f.adjustedQualifiedReal ≥ f.adjustedGross) f.adjustedQualifiedReal,
   numbers (60 ≤ period && period ≤ 96) period,
   numbers (h.monthsOwnedInQualifiedUseToDeath ≥ 60) h.monthsOwnedInQualifiedUseToDeath,
   numbers (h.participationAndTackingPeriodsVerified && period ≥ 60) period,
   baseLine x.agreement.agreementAndDesignationFiled x.allDesignatedFMV,
   taxLine (goodUse x) "Qualified use.",
   taxLine (farmActivity use) "Farm used for farming purposes.",
   taxLine (use == .otherBusiness) "Other trade or business.",
   taxLine (certifiedFacts x) "Test estate and property values before special valuation, net of deductible secured debt.",
   baseLine (certifiedFacts x) f.adjustedGross,
   baseLine (certifiedFacts x) f.allRelevantAdjustedBusiness ++ baseLine (certifiedFacts x) f.adjustedQualifiedReal,
   taxLine shift "Use the shifted test for material participation.",
   quarterDate (shift && h.continuousSocialSecurityOldAgeStart.isSome) (h.continuousSocialSecurityOldAgeStart.getD death),
   quarterDate (shift && h.continuousDisablingImpairmentStart.isSome) (h.continuousDisablingImpairmentStart.getD death),
   quarterDate shift ((earlierOnset h).getD death),
   taxLine h.continuousDisablingImpairmentStart.isSome "Impairment prevents material participation.",
   taxLine (shift && period ≥ 60) "Treat that participation period as immediately preceding death for (c)(6)(B)(i).",
   numbers prior h.extraSurvivingManagementMonths,
   taxLine prior "Disregard the first estate's designation and election when testing this spousal rule.",
   quarterDate (prior && shift && period ≥ 60) ((earlierOnset h).getD death)]

def farmAgreementLines (a : UseAgreement) : List EstimateLine :=
  let made := a.electedTimelyOnReturn && a.agreementAndDesignationFiled
  let incomplete := made && cureNeeded a
  [taxLine (electedUse a) "Irrevocable election on the §2001 return.",
   taxLine (electedUse a) "Written consent of all living holders of present or future interests binds them to subsection (c).",
   taxLine incomplete "Allow a reasonable cure period following notice.",
   taxLine (made && a.informationMissing) "Supply the missing election information.",
   taxLine (made && a.interestedPersonsMissing) "Supply the missing signatures or agreement information.",
   numbers incomplete (min 90 a.allowedCureDays) ++
     taxLine (incomplete && electedUse a) "Timely correction accepted."]

def familyAndFarmLines (x : RuralEstate) (e : FarmEvent) : List EstimateLine :=
  let k := x.heir
  let y := x.useAtDeathByFamily
  [taxLine (goodUse x) "Apply the family and use definitions.",
   taxLine (qualifiesAsHeir x) "Qualified heir." ++
     taxLine (e.disposed && e.withinHeirFamily) "Family transferee succeeds for this interest.",
   taxLine (k != .other) "Member of the family.",
   taxLine (k == .ancestor) "Ancestor.",
   taxLine (k == .spouse) "Spouse.",
   taxLine (k == .descendant || k == .spouseDescendant || k == .parentDescendant) "Lineal descendant in an allowed branch.",
   taxLine (k == .spouseOfSuchDescendant) "Spouse of a covered descendant.",
   taxLine x.adoptedIncluded "Count legal adoption as parentage.",
   baseLine (participationUsed x.history ≥ 60) x.functionalImprovements,
   taxLine (farmActivity y) "Farm includes the specified agricultural, horticultural and timber property.",
   taxLine (farmActivity y) "Farming purpose.",
   taxLine (y == .cropsOrAnimals) "Cultivation, husbandry or harvesting.",
   taxLine (regularProduction y) "Regularly produced more than half the unmanufactured commodity handled on the farm.",
   taxLine (y == .growingTrees || y == .cuttingTrees) "Tree husbandry or cutting.",
   taxLine (y == .marketTreesWithoutMilling) "Preparation of trees for market.",
   taxLine x.history.participationAndTackingPeriodsVerified "Participation assessed similarly to §1402(a)(1)."]

def appraiseFarmLines (x : RuralEstate) : List EstimateLine :=
  let p := x.prices
  let u := x.useAtDeathByFamily
  let formula := !factorMethod p u
  let share := formula && !p.comparableCashAvailable
  let five := yearsOK x.death.year p
  let avg := rentNetTax p
  let produce := (p.years.map (fun r => r.produceReceived.getD 0)).sum
  let costs := (p.years.map (·.lessorCashCosts)).sum
  let known := share && five && p.years.all (fun r => r.produceReceived.isSome)
  [optionalDollars formula (farmPrice x.death.year u p),
   shareLine (formula && five && avg.any (fun v => v ≥ 0)) (avg.getD 0).toNat 5,
   farmRate (formula && five) (bankPoints p) 50000,
   numbers (formula && five) (x.death.year-5) ++ numbers (formula && five) (x.death.year-1),
   taxLine share "Substitute net share rental for gross cash rental.",
   shareLine (known && produce ≥ costs) (produce-costs) 5,
   baseLine known produce,
   baseLine known costs,
   taxLine (!formula) "Skip the rent divided by interest calculation.",
   taxLine (!p.comparableCashAvailable && !p.comparableShareAvailable) "No qualifying comparables.",
   taxLine p.electedByFactors "Executor elects the factors method.",
   optionalDollars (!formula) p.finalFactorsAppraisal,
   optionalDollars (!formula) p.capitalizedExpectedIncome,
   optionalDollars (!formula) p.capitalizedComparableRent,
   optionalDollars (!formula) p.differentialAssessment,
   optionalDollars (!formula) p.comparableSales,
   optionalDollars (!formula) p.otherFactor]

def passageAndWoodLines (x : RuralEstate) (e : FarmEvent) : List EstimateLine :=
  let v := x.passes
  let u := x.useAtDeathByFamily
  let y := x.previousReplacement
  let exchanged := y.kind == .likeKind1031
  let converted := y.kind == .converted1033a1 || y.kind == .timelyPurchase1033a2
  let replacement := y.sameQualifiedUseAndNonrecognition && (exchanged || converted)
  [taxLine (v != .none) "Acquired from or passed from the decedent.",
   taxLine (v == .section1014) "Passage under §1014(b).",
   taxLine (v == .estate) "Acquired from the estate.",
   taxLine (v == .includedTrust) "Acquired from a trust to the extent included.",
   taxLine x.communityEqualizationApplied "Include the survivor's share to equalize the treatment of community property.",
   quarterDate (e.requestedMaximum.any California.Date.valid) (later (e.requestedMaximum.getD x.death) 12) ++
     taxLine e.sufficientBond "Discharge the heir from personal liability and provide written evidence.",
   numbers true (countedManagement e.material),
   taxLine (woodlandElection x) "Treat growing trees as part of the qualified woodland.",
   taxLine (woodQualified x) "Qualified woodland.",
   taxLine (timberActivity u) "Timber operations.",
   taxLine x.identifiableTimberArea "Identifiable recordkeeping area.",
   taxLine (timberActivity u) "Apply the timber operations definition.",
   taxLine (u == .growingTrees || u == .cuttingTrees) "Planting, care or cutting of trees.",
   taxLine (u == .marketTreesWithoutMilling) "Market preparation without milling.",
   taxLine (woodlandElection x) "The woodland election on the estate return is irrevocable.",
   baseLine replacement (tackedProperty y),
   baseLine replacement (y.replacementAtReceipt-tackedProperty y),
   taxLine replacement "Apply the predecessor period rules.",
   baseLine replacement y.replacementAtReceipt,
   taxLine (replacement && exchanged) "Acquired in a §1031 exchange.",
   taxLine (replacement && converted) "Acquired with §1033 nonrecognition.",
   taxLine replacement "Continues the same qualified use.",
   baseLine replacement y.formerAtDisposal,
   baseLine (replacement && exchanged) y.formerAtDisposal,
   baseLine (replacement && converted) y.formerAtDisposal]

end TaxLaw.IncomeDeductionsLaw
