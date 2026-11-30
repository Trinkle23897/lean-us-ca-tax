import TaxLaw.AnnualEnergyElection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open SpecialExcise (Credit)

def grossShifting (x : AnnualEnergyContract) :=
  (annualElection x).bind (·.shiftedBeforeReassessment)
def directChoice (x : AnnualEnergyContract) :=
  x.details.election == .directPay && (grossShifting x).isSome

def payableTypes (x : AnnualEnergyContract) : CreditRows :=
  let p := x.details
  let c := p.credit
  let shift := (grossShifting x).getD 0
  let pay := directChoice x
  let vehicle := pay && ownerAtEntityLevel x.owner
  let listed := listedOwner x.owner
  let able := electionLive x && !listed && pay
  let revoked := x.electionTerm.bind (·.irrevocablyRevokedBeginning)
  let manufactured := c == .manufacturing
  let endYear := (x.electionTerm.map (fun t => min 2032 (t.firstYear+4))).getD 0
  [[money pay shift, note pay "Gross election. Compute net payment before §38(d) ordering under §1.6417-2(e)",
    requireReview (annualElection x).isNone "Confirm original credit, taxpayer, elected period, filing dates and registration",
    money (x.grant.isSome && pay) ((x.grant.map creditNetOfGrant).getD 0)],
   [note (SpecialExcise.directKind p) "Applicable credit subject to the more limited elections for ordinary taxpayers"]] ++
  ([Credit.station30CBusiness,.renewable,.sequestration,.nuclear,.hydrogen,.commercial45Wd3,
    .manufacturing,.cleanProduction,.cleanFuel,.energy,.advancedProject,.cleanInvestment].map
    (fun code => [money (pay && c == code) shift])) ++
  [[note vehicle "Choose payment at the level of the entity directly holding the property"],
   [money vehicle shift],
   [money vehicle 0, note vehicle "Reduce credit before allocating shares"],
   [money vehicle shift, note vehicle "The elected amount is tax-exempt income under §§705 and 1366"],
   [note (vehicle && x.owner == .partnership) "Allocate exempt income in proportion to year-specific credit shares"],
   [money (x.owner == .electingPartnerForEntityProperty) 0],
   [note vehicle "Refund treatment under 31 USC §1324"],
   [note true "Election definitions and procedures"],
   [note listed "Applicable entity under §6417(d)(1)(A)"]] ++
  ([EnergyOwner.exempt,.stateOrSubdivision,.valleyAuthority,.tribal,.alaskaNative,.ruralElectric].map
     (fun owner => [note (x.owner == owner) "Member of this listed entity class"])) ++
  [[money (able && c == .hydrogen) shift],
   [money (able && c == .sequestration) shift, note (c == .sequestration) "Only original post-2022 capture equipment"],
   [money (able && manufactured) shift, note manufactured "Production of eligible components after 2022"],
   [countWhen (able && manufactured) endYear],
   [countWhen (manufactured && !listed && revoked.isSome) (revoked.getD 0),
    note manufactured "Revocation applies for the designated and all remaining years, and is irrevocable"],
   [money (manufactured && electionLive x) 0, note manufactured "No §6418 transfer during the live election"],
   [note able "Elect by Treasury's prescribed timing and manner"],
   [countWhen (!listed) 2032],
   [note pay "Compute the elected credit under the special eligibility assumptions"],
   [note pay "Disregard §50(b)(3) and (4)(A)(i)"],
   [note pay "Treat the property as used in the entity's trade or business"]]

def paymentPeriods (x : AnnualEnergyContract) : CreditRows :=
  let p := x.details
  let reg := x.filing
  let t := x.electionTerm
  let pay := directChoice x
  let method := p.election == .directPay
  let first := (t.map (·.firstYear)).getD 0
  let last := min 2032 (first+4)
  let revoked := t.bind (·.irrevocablyRevokedBeginning)
  let ordinary := !listedOwner x.owner
  let production := p.credit == .renewable
  let capture := p.credit == .sequestration
  let hydrogen := p.credit == .hydrogen
  let clean := p.credit == .cleanProduction
  let endBefore := ISO.afterMonths p.firstInServiceOrBiofuelSaleUse (productionTerm p.credit*12)
  let publicDeadline := reg.governmentWithoutOrdinaryReturn
  let correction := (annualElection x).bind (·.review)
  let audit := correction.isSome && pay
  let extra := (correction.map (·.extraCents)).getD 0
  let amount := (correction.map (·.excess)).getD 0
  [[clause method False (.date reg.electionDeadline)],
   [note (method && publicDeadline) "Use Treasury's prescribed deadline for a government without a §6011 or §6033(a) return"],
   [note (method && !publicDeadline) "Use extended return deadline subject to the 180-day enactment floor"],
   [note method "Election is irrevocable and generally applies to credits for the elected tax year"],
   [note production "Special §45 election"],
   [note production "Apply separately per facility"],
   [countWhen (pay && production) first],
   [clause (pay && production) False (.date endBefore), note production "Exclusive end of the original ten-year credit period"],
   [note capture "Special §45Q election"],
   [note capture "Elect separately for equipment originally placed in service"],
   [countWhen (pay && capture && ordinary) last, note capture "Four subsequent years must end before January 1, 2033"],
   [clause (pay && capture && !ordinary) False (.date endBefore), note capture "Use the twelve-year capture credit period"],
   [money (capture && ordinary && electionLive x) 0, note capture "No transfer while this election is live"],
   [countWhen (capture && ordinary && revoked.isSome) (revoked.getD 0), note capture "Irrevocable revocation for remaining years"],
   [note hydrogen "Special §45V election"],
   [note hydrogen "Elect separately per clean hydrogen facility"],
   [countWhen (pay && hydrogen) first, note hydrogen "Service-year election with one-year enactment transition for older facilities"],
   [countWhen (pay && hydrogen && ordinary) last, note hydrogen "Four subsequent years must end before January 1, 2033"],
   [note (pay && hydrogen && !ordinary) "Election applies to all subsequent years for the facility"],
   [money (hydrogen && ordinary && electionLive x) 0, note hydrogen "No transfer during the live election"],
   [countWhen (hydrogen && ordinary && revoked.isSome) (revoked.getD 0), note hydrogen "Revocation for remaining years cannot be withdrawn"],
   [note clean "Special §45Y election"],
   [note clean "Elect separately per clean electricity facility"],
   [countWhen (pay && clean) first],
   [clause (pay && clean) False (.date endBefore), note clean "Exclusive end of the ten-year credit period"],
   [clause pay False (.date (deemedPaidDay reg))],
   [note (pay && publicDeadline) "Later of hypothetical §6033(a) due date and submission of claim"],
   [note (pay && !publicDeadline) "Later of actual filing and unextended due date"],
   [note pay "Prerequisite property and year registration and anti-duplication information"],
   [clause audit False (.cents ((correction.map (·.determinationYearIncreaseCents)).getD 0)),
    note audit "Increase tax in determination year even for a tax-exempt entity"],
   [money audit amount],
   [clause audit False (.cents extra)],
   [money (audit && p.agencyAcceptsReasonableCause) 0, note audit "Reasonable cause waives only the 20 percent addition"],
   [money audit amount, note audit "Compute excess by property and year"],
   [money audit p.paymentOrBuyerClaim],
   [money audit (p.agencyFinalAllowable.getD 0), note audit "Recompute without §38(c) and with §6417(d)(2)"],
   [note (p.starts.stamp > 20250704) "Excess resulting from a §6662(m)(2) disallowance is subject to this procedure"],
   [money pay 0, note pay "No unused elected credit. Full amount deemed allowed for other purposes"],
   [note x.mirrorJurisdictionClaim "Mirror code omits §6417"],
   [note pay "Apply similar §50 basis and recapture rules subject to the statutory exception"],
   [note true "Treasury guidance prevents duplication, fraud and improper or excessive payments"]]

end TaxLaw.BusinessCreditsLaw
