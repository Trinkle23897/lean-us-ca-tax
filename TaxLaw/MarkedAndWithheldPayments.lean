import TaxLaw.DeferredPaymentAtExit

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def exitAccountTreatment : DesignatedAccount → String
  | .iraExceptSEPAndSIMPLE => "Individual retirement plan. SEP and SIMPLE arrangements use compensation rules."
  | .tuition529 => "§529 qualified tuition program."
  | .able => "§529A qualified ABLE program."
  | .coverdell => "§530 Coverdell education savings account."
  | .healthSavings => "§223 health savings account."
  | .archerMSA => "§220 Archer MSA."
def terminationEffects (x : ExitEvents) : List Finding :=
  let z := taxOnExit x
  let valid := z.isSome
  let q := departureAfterServices x
  let r := International.exitItems q
  let t := q.test
  let citizen := t.how matches .citizen ..
  let taxable := valid && r.covered
  let actual := taxable && !q.taxableAgainAtDistributionOrGift
  let drop := q.valuationDate
  let elect := x.deferredLot
  let delay := z.bind (·.collection)
  let d := q.compensation
  let eligible := International.eligibleLater d
  let trust := actual && q.trust.nongrantorBeneficiaryOnPriorDay
  let n := amountIf taxable
  let note := fun b => instructionIf (taxable && b)
  let test := fun b => instructionIf (valid && b)
  let deems := fun k => amountIf (taxable && x.kind == k) d.presentValueOrVestingInclusion
  let event := fun b => optionalDate (if valid && b then r.statusLoss else none)
  let events := match t.how with
    | .citizen a b c e => (a,b,c,e)
    | _ => (none,none,none,none)
  let count := match t.how with
    | .noncitizen _ lpr omitted => lpr-omitted
    | _ => 0
  let nonearly := note true "Disregard early distribution tax on the deemed receipt."
  let adjusted := note true "Adjust later distributions to account for this inclusion."
  -- Sale, exclusion and asset-specific payment election.
  [event true ++ reviewIf (!valid) "Confirm covered status, prior-day valuations, holdings, deferred items, and timing.",
   dateIf taxable drop, balanceIf taxable r.gainsAfterExclusionBeforeLossLimits,
   n r.grossDeemedGains,
   balanceIf taxable ((q.aggregateEligibleStock.map (fun a => min 0 (International.changeAtExit a))).sum) ++
     note true "Other loss limitations apply apart from wash sales.",
   balanceIf taxable ((r.sharesWithExactFractions.map (·.laterAdjustment)).sum) ++
     note true "Adjust subsequent gain or loss before the exclusion.",
   n r.excludedGains,n 890000,n 600000,n 290000,n 890000,
   optionalDate (delay.bind (·.paymentDue)),
   optionalAmount (delay.map (·.dueOnLot)) ++
     ratioIf delay.isSome ((delay.map (·.shareNumerator)).getD 0) ((delay.map (·.shareDenominator)).getD 1),
   optionalDate (elect.bind (·.deathReturnDue)) ++ optionalDate (elect.bind (·.securityFailureBeyondCure)),
   reviewIf (elect.isSome && delay.isNone) "Obtain adequate security, an irrevocable lot election and treaty waiver.",
   note delay.isSome "Security accepted.",
   note (elect.any (·.collateral == .acceptedBond)) "Accepted bond.",
   note (elect.any (·.collateral == .otherAccepted)) "Other adequate collateral.",
   note (elect.any (·.treatyCollectionWaiver)) "Irrevocable collection-treaty waiver.",
   countIf delay.isSome ((elect.map (·.lotNumberFromZero)).getD 0),
   optionalDate (delay.map (·.interestFrom)),
   -- Deferred compensation and specified accounts.
   note true "Separate special items from marked property.",
   n d.presentValueOrVestingInclusion,n r.deemedAccountPayment,
   note q.trust.nongrantorBeneficiaryOnPriorDay "Interest in nongrantor portion excluded from the mark.",
   centsIf (actual && eligible) r.laterCompensationHoldCents,
   amountIf (actual && eligible) d.laterTaxablePayment,
   amountIf (taxable && !eligible) r.currentCompensation,
   amountIf (taxable && !eligible && !d.specialUnvestedRights) r.currentCompensation,
   amountIf (taxable && r.deemedFullyVested) r.currentCompensation,
   nonearly, adjusted,
   note eligible "Eligible for withholding on subsequent payments.",
   note d.eligiblePayor "Qualifying payor.",
   note (d.eligiblePayor && !x.foreignPayorElectsUSStatus) "U.S. payor.",
   note x.foreignPayorElectsUSStatus "Foreign payor satisfies U.S.-treatment election requirements.",
   note (d.informed && d.waiver) "Recipient notice and treaty waiver.",
   note d.informed "Payor notified.",
   note d.waiver "Withholding treaty waiver.",
   n d.presentValueOrVestingInclusion,
   deems .plan219g5, deems .foreignPlan, deems .otherDeferred, deems .untaxedProperty83,
   n x.exemptForeignServicePresent ++ n x.exemptForeignServiceWhenPaid,
   note (actual && eligible) "Chapter 3 withholding administration.",
   note (actual && eligible) "Apply §871 tax.",
   note (actual && eligible) "Suppress duplicate §1441 and chapter 24 withholding.",
   n r.deemedAccountPayment,
   dateIf taxable drop ++ optionalAmount (z.map (·.taxableOnAccount)),
   nonearly, adjusted,
   n q.eligibleCashDeferredAccount ++ note true (exitAccountTreatment x.specified),
   -- Trust and status tests.
   amountIf trust q.trust.valueOfProperty,
   centsIf trust r.laterTrustHoldCents,
   amountIf trust r.recognizedByTrust,
   amountIf trust q.trust.amountTaxableToUSOwner,
   note trust "Portion not treated as owned under subpart E immediately before loss.",
   note trust "Trustee distribution rules.",
   note trust "Apply compensation withholding administration by analogy.",
   note trust "Deemed treaty waiver subject to agreed alternative treatment.",
   dateIf trust drop,
   event true,
   test r.covered "Covered expatriate." ++ test (!r.covered) "Outside covered status.",
   test r.specialDualOrMinor "Financial tests alone waived. Certification remains required.",
   test (citizen && t.dualBirthContinuesAndTaxedThere && t.residentSPTYearsInLast15 ≤ 10) "Dual citizenship exception.",
   test (citizen && t.dualBirthContinuesAndTaxedThere) "Dual at birth and continuing taxable residence there.",
   countIf (valid && citizen) t.residentSPTYearsInLast15,
   test (citizen && t.before18Years6Months) "Loss before age eighteen and a half.",
   countIf (valid && citizen) t.residentSPTYearsBeforeLoss,
   note q.taxableAgainAtDistributionOrGift "Suspend §877A(d)(1), (f), and §2801 during renewed citizen or resident taxation.",
   event true,event citizen,event (!citizen),
   event true,event citizen,event (!citizen),
   event citizen,
   optionalDate (if events.2.2.1.isSome then events.1 else none),
   optionalDate (if events.2.2.1.isSome then events.2.1 else none),
   optionalDate events.2.2.1,optionalDate events.2.2.2,
   test (citizen && events.2.2.1.isNone) "Renunciation or statement requires approval evidenced by a certificate.",
   countIf (valid && !citizen) count,
   nonearly,
   dateIf taxable drop,
   note true "Close replacement-period relief on the prior day.",
   optionalAmount (z.map (·.amountOfTaxesAccelerated)),
   n ((r.sharesWithExactFractions.map (·.basisExitOnly)).sum),
   optionalAmount (z.map (·.gain684BeforeDeemedSale)),
   amountIf valid r.statementPenalty ++ centsIf valid r.recipient708Cents]
end TaxLaw.CorporateEarningsLaw
