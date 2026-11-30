import TaxLaw.ResearchBasisReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def basicResearchRows (b : BasicStudy) : CreditRows :=
  let payments := b.payments
  let active := !payments.isEmpty
  let valid := active && annualBasicKnown false b
  let yes := eligibleBasics false b
  let paid := basicSpending false b
  let excess := outsideQRE false b
  let donor := b.firm == .regularCorporation
  let university := yes.any (·.payee == .university3304 true)
  let institute := yes.any (·.payee == .scientificResearch501c3)
  let promoter := fun (f : Bool → Bool → Bool → Bool) => yes.any (fun p =>
    match p.payee with | .universityResearchPromoter c6 grants basic => f c6 grants basic | _ => false)
  let promotes := promoter (fun _ _ _ => true)
  let grants := yes.any (fun p => match p.payee with | .grantsOnly .. => true | _ => false)
  let anchors := b.baseEnds == 1983 || b.baseEnds == 1984
  [[note active "Calculate basic research separately",requireReview (active && !valid) "Check basic payment allocation and historical basis"],
   [money valid paid],
   [money valid excess],
   [money valid paid],
   [money valid (totalBasicBase false b)],
   [money valid (allocatedContract false b),clause valid False (.cents (basicQRECents false b)),
    note valid "Apply the relevant contract percentage to the portion below the base"],
   [note active "Test the payee and agreement"],
   [money (valid && donor) paid,note (valid && donor) "Corporate cash payments"],
   [note (payments.any (·.writtenCash)) "Written research agreement"],
   [note (yes.any (·.payeePerforms)) "Research performed by payee"],
   [note (promotes || grants) "Payee performance waived under §41(e)(6)(C) or (D)"],
   [money valid (totalBasicBase false b)],
   [money valid (minimumBasicStudy false b)],
   [money valid (effortAmount b)],
   [note valid "Minimum basic amount"],
   [money valid (minimumBasicStudy false b)],
   [fractional valid (b.averageInHouse+b.averageContract) 100],
   [money valid b.averageInHouse],
   [money valid b.averageContract],
   [money valid b.treatedAsContractInBase],
   [fractional (valid && !b.fullYearInBase) paid 2,note (valid && !b.fullYearInBase) "Apply 50% floor"],
   [note valid "Maintenance of effort"],
   [money valid (effortAmount b)],
   [money valid (adjustedGiving b)],
   [money valid b.averageNondesignated],
   [note valid "Apply the §1(f)(3) adjustment for the year the tax year begins"],
   [money valid b.currentNondesignated],
   [note valid "Nondesignated payments to qualified educational entities"],
   [note valid "Deductible under §170"],
   [note valid "Remove prior credit amounts"],
   [note valid "Exclude amounts used for base period credits"],
   [note valid "Exclude amounts used for basic payments"],
   [countWhen (valid && anchors) (adjustmentAnchor b)],
   [countWhen (valid && !anchors) (adjustmentAnchor b)],
   [countWhen valid yes.length],
   [note university "Educational organization"],
   [note university "Higher education under §3304(f)"],
   [note university "Educational organization under §170(b)(1)(A)(ii)"],
   [note institute "Other research organization"],
   [note institute "Exempt §501(c)(3)"],
   [note institute "Primarily conducts scientific research"],
   [note institute "Exclude a private foundation"],
   [note promotes "Qualifying promotion organization"],
   [note promotes "Exempt status under one of two categories"],
   [note (promoter (fun c6 _ _ => !c6)) "§501(c)(3) outside private foundations"],
   [note (promoter (fun c6 _ _ => c6)) "§501(c)(6)"],
   [note promotes "§501(a) exemption"],
   [note promotes "Primarily promotes university scientific research under written agreements"],
   [note promotes "Current spending meets either test"],
   [note (promoter (fun _ allFunds _ => allFunds)) "Substantially all funds"],
   [note (promoter (fun _ _ allPayments => allPayments)) "Substantially all basic payments"],
   [note promotes "Grants to or basic research contracts with eligible universities"],
   [note grants "Grant maker outside the preceding research and promotion categories"],
   [note grants "Exempt §501(c)(3) other than a private foundation before election"],
   [note grants "Established and maintained by a qualifying sponsor established before July 10, 1981"],
   [note grants "Exclusively makes written-agreement basic research grants to eligible universities"],
   [note grants "Private foundation election except §4940. Revocation requires consent"],
   [note active "Research location and purpose"],
   [note (yes.any (·.originalScientificNoncommercial)) "Original scientific investigation without a specific commercial objective"],
   [note (payments.any (fun p => p.location == .foreign || p.location == .puertoRicoOrPossession)) "Exclude basic work outside the US"],
   [note (payments.any (·.artsSocialHumanities)) "Exclude social sciences, arts and humanities"],
   [countWhen valid b.baseEnds,note valid "Three years before the first tax year beginning after 1983"],
   [money valid excess],
   [note valid "Exclude basic-only amount from current QRE"],
   [note valid "Exclude basic-only amount from historical base"],
   [note valid "Treat payments as business spending when paid, including contracted work"],
   [note active "Corporation requirement"],
   [note (active && b.firm == .sCorporation) "S corporation excluded"],
   [note (active && b.firm == .personalHolding) "§542 company excluded"],
   [note (active && b.firm == .service) "§414(m)(3) service organization excluded"]]

def historyTransferRows (entry : Option BusinessTransfer) : CreditRows :=
  let a := entry.getD (boughtStudy 0)
  let valid := entry.any transferAdjusts
  let buyer := valid && a.buyer
  let seller := valid && !a.buyer
  let first := a.yearsAfterSale == 0
  let overlap := buyer && !a.sameTaxYears
  let q := transferredHistory a MeasurementSlice.qre
  let g := transferredHistory a MeasurementSlice.gross
  let (n,d) := alignedHistory a.slices MeasurementSlice.qre
  let (r,t) := alignedHistory a.slices MeasurementSlice.gross
  let restore := seller && !first && a.yearsAfterSale ≤ 3 && a.qualifyingReimbursement > 0
  [[note valid "Adjust this measurement year",requireReview (entry.isSome && !transferFactsKnown a) "Verify dates and measurement periods"],
   [note buyer "Increase buyer's expense and receipt history for the acquired major business portion"],
   [money buyer q],
   [money (buyer && first) q],
   [money (buyer && !first) q],
   [money buyer g],
   [fractional (buyer && first) (a.daysFromSale*n) (a.daysInSaleYear*d)],
   [fractional (buyer && first) n d],
   [countWhen (buyer && first) a.daysFromSale],
   [countWhen (buyer && first) a.daysInSaleYear],
   [note overlap "Tax years start on different dates"],
   [note overlap "Use buyer's tax years"],
   [countWhen overlap a.slices.length,note overlap "Allocate seller's amounts equally across days of each seller year"],
   [fractional overlap n d],
   [fractional overlap r t],
   [countWhen valid a.measurementDays,note valid "Prior period used to determine current credit"],
   [note seller "Seller furnished necessary information. Decrease historical expenses and receipts"],
   [money (seller && first) q,money (seller && first) g],
   [fractional (seller && first) n d,fractional (seller && first) r t],
   [countWhen (seller && first) a.daysFromSale],
   [countWhen (seller && first) a.daysInSaleYear],
   [money (seller && !first) q,money (seller && !first) g],
   [money restore (restoredBase a),note restore "Restore fixed-base expenses for qualifying reimbursements"],
   [money restore a.aggregateReductionForFixedBase],
   [money restore (a.fixedBaseYearsAffected*a.qualifyingReimbursement)]]

def consolidatedResearchRows (x : StudyYear) (entry : Option BusinessTransfer) : CreditRows :=
  let g := x.groupAllocation
  let v := annualLabCredit false x
  let corp := g.any (·.controlledCorporations)
  let trade := g.isSome && !corp
  let portion := (v.map (·.before280C)).getD 0
  let funds := x.items.filterMap LabItem.fund
  let relevant := !funds.isEmpty
  [[note true "Aggregation and special rules"],
   [note corp "Corporate controlled group"],
   [note corp "Use one taxpayer for determination"],
   [money (v.isSome && corp) portion,note corp "Proportionate QRE, basic and energy share"],
   [note trade "Commonly controlled businesses"],
   [note trade "Use one taxpayer including noncorporate activities"],
   [money (v.isSome && trade) portion,note trade "Proportionate QRE, basic and energy share"],
   [note trade "Apply regulations based on corporate group principles"],
   [note true "Use §52(d) flow-through rules as prescribed"],
   [note true "Allocate partnership credit under the regulations"]] ++
  historyTransferRows entry ++
  [[note true "Annualize short periods as prescribed"],
   [note corp "Use modified §1563(a)"],
   [note corp "Parent-subsidiary threshold exceeds 50%"],
   [note corp "Disregard §1563(a)(4) and (e)(3)(C)"],
   [money relevant (energySpending false x)],
   [note relevant "Qualify under either primary energy research purpose"],
   [note (funds.any (·.primarilyEnergyExempt501c3)) "Exempt §501(c)(3) primarily conducting energy research"],
   [note (funds.any (·.primarilyEnergyInPublicInterest)) "Primarily conducting public-interest energy research"],
   [note (funds.any (·.privateFoundation)) "Exclude private foundations"],
   [note (funds.any (fun f => (f.unrelatedPayersAfter52.filter (· > 0)).length ≥ 5)) "Five or more unrelated payers"],
   [countWhen relevant (funds.filter energySupported).length,note relevant "Disallow a single payer above 50%"],
   [note relevant "Consolidate §52 persons for payer and concentration tests"],
   [note relevant "Limit to US, Puerto Rico and possessions"],
   [money relevant (energySpending false x),note relevant "Exclude this payment from basic and ordinary pools"],
   [note relevant "Energy projects must qualify under §41(d)"]]

end TaxLaw.BusinessCreditsLaw
