import TaxLaw.LossOwnershipFindings

namespace TaxLaw.CorporateEarningsLaw

def recognizedRows382 (x : LossLimitFacts) : List Finding :=
  let c := x.company
  let d := stockDate c
  let y := x.measured
  let r := x.recognition
  let a := r.position
  let increase := actualRBIG x
  let loss := actualRBIL x
  let ready := validLimitFacts x
  let binding := (appliedRestriction x false).join.isSome
  let period := binding && recognitionYear d y
  let gainRule := period && unrealizedGain a > 0
  let lossRule := period && unrealizedLoss a > 0
  let smallGain := period && r.election338Connected && unrealizedGain a == 0 && adjustedSpread a false > 0
  let v := itemSum r d y false
  let useLossValue := decide (unrealizedLoss a > 0)
  let value := marketForBuiltIn a useLossValue
  let allocated := period && beforeDays382 x > 0
  let showSale := instructionIf period
  [instructionIf binding "Apply built-in gain and loss rules for this ownership change.",
   amountIf gainRule increase,
   amountIf gainRule (unrealizedGain a-r.priorGains),
   amountIf gainRule (unrealizedGain a),
   amountIf gainRule r.priorGains,
   amountIf lossRule loss,
   amountIf lossRule (unrealizedLoss a-r.priorLosses),
   amountIf lossRule (unrealizedLoss a),
   amountIf lossRule r.priorLosses,
   amountIf smallGain (actual338Gain x),
   amountIf smallGain (v .election338),
   amountIf smallGain (adjustedSpread a false).toNat,
   amountIf period (v .gain+v .election338),
   showSale "Require proof the old corporation held the asset immediately before the change.",
   showSale "Cap gain by proved appreciation.",
   showSale "Use change-date market value.",
   showSale "Subtract change-date adjusted basis.",
   amountIf period (v .loss),
   showSale "Exclude assets proved absent immediately before the change.",
   showSale "Exclude the proved excess over pre-change decline.",
   showSale "Use change-date adjusted basis.",
   showSale "Subtract change-date market value.",
   amountIf period (v .depreciationAmortizationDepletion),
   balanceIf ready (adjustedSpread a useLossValue),
   amountIf ready value, amountIf ready (positionBasis a),
   instructionIf (ready && c.valuation.contraction > 0) "Measure net spread after prescribed contraction adjustments.",
   shareIf ready (min (3*value) (20*10000000)) 20,
   shareIf ready (3*value) 20,
   amountIf ready 10000000,
   amountIf (ready && unrealizedGain a+unrealizedLoss a == 0) 0,
   instructionIf ready "Remove cash and near-basis marketable securities subject to regulations.",
   amountIf ready (positionValue a .excludedCash),
   amountIf ready (positionValue a .excludedStableSecurity),
   amountIf lossRule (x.disallowedBuiltInCapital+x.disallowedBuiltInOrdinary),
   amountIf lossRule x.disallowedBuiltInCapital ++ amountIf lossRule x.disallowedBuiltInOrdinary ++
     instructionIf lossRule "Capital and operating loss carryforwards respectively.",
   instructionIf lossRule "Later deduction remains subject to the pre-change limitation.",
   instructionIf allocated "Adjust the change-year split.",
   amountIf allocated x.incomeForAllocation ++
     instructionIf allocated "Exclude §382(h)(5) gains and losses from ratably allocated income.",
   amountIf allocated (increase+actual338Gain x) ++
     instructionIf allocated "These increases escape day proration. Apply any special second-change zero.",
   amountIf period (v .earlierIncome),
   amountIf period (v .earlierDeduction),
   balanceIf ready ((a.accruedIncomeAdjustment : Int)-a.accruedDeductionAdjustment),
   dateIf ready d ++ dateIf ready (ISO.afterMonths d 60) ++
     instructionIf ready "Recognition runs from the change up to, excluding, its fifth anniversary.",
   dateIf (ready && recognitionYear d y) y.ends,
   amountIf (ready && Elections.eighty a.acquiredValueInRelatedTwelveMonths) (marketForBuiltIn a true),
   instructionIf ready "Track substituted-basis property into and out of nonrecognition transactions under regulations."]

def attributionRows382 (x : LossLimitFacts) : List Finding :=
  let ok := validLimitFacts x
  let c := x.company
  let v := c.valuation
  let d := stockDate c
  let owners := c.owners
  let valid := instructionIf ok
  let tacks := fun h => instructionIf (ok && owners.ownership.any (·.tacksAs == h))
  let tacked := ok && owners.ownership.any (·.tacksAs != .ordinary)
  let limit := (appliedRestriction x false).join
  let ordered := limit.isSome
  let start := firstOfEndingYears d 2
  let recent := (v.contributions.filter (fun k => start.stamp ≤ k.made.stamp)).map (·.attributableValue)
  [valid "Apply the value, ordering and attribution adjustments.",
   amountIf ok (contributionsReduction v d),
   amountIf ok recent.sum ++ valid "Notice 2008-78 permits the facts and safe harbors instead of a presumption based on timing alone.",
   amountIf ordered (limit.getD 0-x.earlierVintageLossesUnused),
   optionalAmount limit,amountIf ordered x.earlierVintageLossesUnused,
   instructionIf ordered "Apply similar vintage rules under §383.",
   instructionIf ordered "Order same-year amounts by limitation.",
   instructionIf ordered "Identify limited pre-change amounts.",
   instructionIf ordered "Identify unrestricted losses from the same year.",
   instructionIf ordered "Absorb the limited amount first.",
   valid "Apply the modified §318 attribution rules.",
   valid "Unify a §318(a)(1) family and omit ordinary (a)(1) and (5)(B) attribution.",
   valid "Attribute outward from entities.",
   valid "Ignore the 50% corporate threshold on outward attribution.",
   valid "Remove the attributed holdings from the entity except as regulations allow.",
   valid "Attribute inward only as permitted by regulation.",
   valid "Test deemed exercise under §382(l)(3) and Reg. §1.382-4(d), including the ownership, control and income tests.",
   valid "Exclude interests analogous to nonstock in attributing from entities.",
   valid "Remove excluded corporate stock.",
   valid "Remove equivalent interests in other entities.",
   valid "Include prescribed contingent purchases, warrants, convertible debt, puts, forfeitable and contractual interests.",
   instructionIf tacked "Transferred stock with a tacked owner history.",
   instructionIf tacked "Identify the governing basis or acquisition route.",
   tacks .inheritance "Section 1014 basis.",
   tacks .giftOrTrust "Section 1015 basis.",
   tacks .interspousal "Section 1041(b)(2) basis.",
   tacks .pecuniary "Pecuniary bequest.",
   tacks .separation "Divorce or separation instrument.",
   instructionIf tacked "Assign the predecessor holding period to the recipient.",
   instructionIf owners.solelyRelativeClassValueFluctuationsDisregarded "Disregard the relative valuation fluctuation."]
end TaxLaw.CorporateEarningsLaw
