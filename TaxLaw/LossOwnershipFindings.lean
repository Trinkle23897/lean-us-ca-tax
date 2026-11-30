import TaxLaw.ChangeYearRestriction

namespace TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (clause)

def changeAndRateRows (x : LossLimitFacts) : List Finding :=
  let c := x.company
  let v := c.valuation
  let e := measuredLimitation x
  let study := appliedRestriction x false
  let ok := study.isSome
  let limited := study.join.isSome
  let cap := study.join.getD 0
  let after := afterDays382 x
  let same := limited && beforeDays382 x > 0
  let allocation := priorAllocation382 x
  let regular := e.adjustedEquityValue*e.rateBP
  let special := actualRBIG x+actual338Gain x
  let ordinary := limited && !secondInCourt c
  let old := ok && lossCorporateStatus x false
  [optionalAmount study.join ++
     instructionIf (ok && !limited) "No limitation from this test for this year." ++
     reviewIf (!ok) "Check testing history, allocations, built-in items, dates, valuations and rule adjustments.",
   instructionIf limited "Determine the ceiling for this ownership change.",
   shareIf limited regular 10000,
   amountIf limited e.adjustedEquityValue,
   instructionIf limited s!"Rate {e.rateBP} basis points.",
   amountIf (limited && x.limitedLossOffsetBeforeCredits ≤ cap) (cap-x.limitedLossOffsetBeforeCredits) ++
     instructionIf limited "Carry unused limit after the further §383 credit reduction." ++
     reviewIf (limited && x.limitedLossOffsetBeforeCredits > cap) "Reconcile limited losses used this year.",
   instructionIf same "Split the year at the change.",
   amountIf same allocation.incomeThroughDate,
   shareIf (same && c.continuedTwoYears && !secondInCourt c) (regular*after) (10000*divisor382 x),
   [clause same False (.days after)],
   [clause same False (.days (calendarDays381 x.measured))],
   amountIf (ordinary && !c.continuedTwoYears) 0,
   amountIf ordinary (special+x.unabsorbedSpecial),
   amountIf ordinary special,
   amountIf ordinary (actualRBIG x),amountIf ordinary (actual338Gain x),
   amountIf ordinary x.unabsorbedSpecial,
   instructionIf old "Identify pre-change losses independently of credits and capital carryovers.",
   amountIf old (x.priorOperatingLoss+allocation.nolThroughDate),
   amountIf old x.priorOperatingLoss,
   amountIf old allocation.nolThroughDate,
   shareIf (old && x.closingElection.isNone) (beforeDays382 x*x.changeYearNetLoss) (calendarDays381 x.measured) ++
     instructionIf (old && x.closingElection.isSome) "Apply the valid closing-of-the-books election.",
   dateIf (ok && after > 0) x.measured.ends,
   amountIf old x.disallowedInterest,
   amountIf ok (reviewedEquity c),
   amountIf ok v.stockIncludingPreferred,amountIf ok v.contraction,
   instructionIf (ok && v.foreignOnlyUSConnectedItems) "Use U.S.-connected items for the foreign company.",
   dateIf ok (stockDate c),
   instructionIf ok s!"Highest adjusted long-term rate in the three months ending here is {e.rateBP} basis points.",
   instructionIf ok "Use the monthly §1274(d) rate.",
   instructionIf ok "Exclude §1274(d)(2) and (3).",
   instructionIf ok "Use the adjusted Table 3 rate for taxable versus exempt obligations."]

def valuePercentage (ok : Bool) (n : Nat) :=
  instructionIf ok s!"{n} millionths of stock value."
def shiftFindings (x : LossLimitFacts) : List Finding :=
  let s := x.company.owners
  let ok := validLimitFacts x
  let a := shiftsAtTest s
  let owner := ok && hasOwnerShift s
  let equity := ok && hasEquityShift s
  let k := s.qualifyingReorganization
  let reset := s.ownership.filterMap (·.worthless) |>.filter (fun w => resetsHolder w s.window.day)
  [instructionIf ok "Measure ownership after each relevant shift.",
   instructionIf (ok && ownershipMoved s) "Aggregate increase exceeds 50 percentage points.",
   valuePercentage ok (Reorg.increases a),
   instructionIf ok "Measure each tracked owner or public group from its own testing-period low." ++
     (a.flatMap fun h => valuePercentage ok h.lowInTestPeriod),
   instructionIf owner "Owner shift.",
   instructionIf owner "The last two positions differ.",
   instructionIf owner "Change affects a tracked 5% holder or public group.",
   instructionIf (equity && k.isSome) "Reorganization equity shift.",
   instructionIf (ok && (k == some .controlledD || k == some .courtG) && !s.distributionMeets354b1)
     "Exclude this D or G reorganization from equity shifts.",
   instructionIf (ok && k == some .changeF) "F is outside the reorganization equity-shift rule.",
   instructionIf (ok && s.otherRegulatedEquityShift) "Other prescribed taxable transaction or offering.",
   instructionIf ok "Pool holders under 5% within each public group before measuring lows.",
   instructionIf equity "Apply equity segregation in this and later transactions.",
   instructionIf equity "Separate groups from each pre-transaction corporation.",
   instructionIf equity "Assume proportional acquisitions from earlier owners unless a different proportion is shown.",
   instructionIf owner "Apply corresponding segregation for owner shifts, subject to regulations.",
   instructionIf (ok && !reset.isEmpty) "Special rule for worthless stock retained by a qualifying 50% holder.",
   instructionIf (ok && !reset.isEmpty) "Deemed acquisition in the next holder year." ++
     reset.flatMap (fun w => dateIf ok (California.Statute.plusDays 1 w.holderYearCloses)),
   instructionIf (ok && !reset.isEmpty) "Remove earlier ownership of those lots.",
   instructionIf ok "Test 50% at any time in the three years ending at the worthless-stock year end."]

def windowAndHolderRows (x : LossLimitFacts) : List Finding :=
  let ok := validLimitFacts x
  let s := x.company.owners
  let w := s.window
  let moved := ok && ownershipMoved s
  let loss := ok && lossCorporateStatus x false
  let netLoss := decide (unrealizedLoss x.recognition.position > 0)
  let instruction := instructionIf ok
  [dateIf ok (startOfTesting w netLoss),
   dateIf ok (firstOfEndingYears w.day 3),
   optionalDate (w.previousChange.map (California.Statute.plusDays 1)),
   dateIf ok (startOfTesting w netLoss) ++
     instructionIf (ok && netLoss) "NUBIL permits an earlier start unless its first accrual year is established.",
   dateIf moved w.day,
   dateIf (moved && hasOwnerShift s) w.day,
   dateIf (moved && hasEquityShift s) w.day,
   instruction "Distinguish ownership, value and loss status.",
   instructionIf loss "NOL, covered interest or net unrealized built-in loss establishes federal loss status.",
   instructionIf (moved && loss) "Identify the old loss corporation.",
   dateIf moved w.day,
   instructionIf loss "Pre-change loss status.",
   instructionIf (moved && loss) "The same entity or its successor may be the new loss corporation.",
   amountIf ok x.incomeForAllocation ++ instruction "Use §172(d) modifications.",
   instruction "Use fair market values.",
   instruction "Except for valuation and regulatory special cases, exclude §1504(a)(4) preferred.",
   instruction "Apply regulatory stock characterization.",
   instruction "Include designated options, convertible debt and other stock equivalents.",
   instruction "Remove nominal stock excluded by regulation.",
   instruction "Compute ownership by value.",
   instruction "Track anyone reaching 5% at any point during the testing period."]
end TaxLaw.CorporateEarningsLaw
