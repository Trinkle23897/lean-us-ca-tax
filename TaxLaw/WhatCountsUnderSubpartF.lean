import TaxLaw.ControlledOperatingDeficits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def companyEarningsRows (x : CappedCompany) : List Finding :=
  let r := incomeAndDeficits x
  let ok := r.isSome
  let n := amountIf ok
  let offset := fun f => optionalAmount (r.map f)
  let boycott := optionalAmount (boycottAdded x)
  let factor := x.cooperation.map internationalFactor
  let c := connectedRemoved x
  let history := matchedDeficit x
  let a := x.activity
  let category := fun k => amountIf (ok && history && a == k) x.incomeSameActivityAfterCap
  let chain := matchedChain x
  let e := Overseas.distributable x.profit
  [offset (·.account.eligible) ++ offset OperatingOffset.taxable ++
     reviewIf (!ok) "Check historical law, rate elections, matching losses and separate recapture categories.",
   n (earnedInsurance x.items),n (earnedFBC x.items-earnedInsurance x.items),boycott,
   amountIf (ok && x.cooperation.isSome) (x.totalNetForBoycott-x.otherwiseIncludedForBoycott-c),
   n x.otherwiseIncludedForBoycott,n c,boycott,
   fractionFinding (ok && factor.isSome) (factor.getD ⟨0,1⟩),
   n x.governmentIllegalFCPA,n (sanctionsAdded x),n x.allocated901jDeductions,
   n c ++ instructionIf (c > 0) "Treaty relief restricted to §884 leaves the ECI exclusion intact.",
   n e ++ offset (·.account.current),offset OperatingOffset.historicTaken,
   amountIf (ok && history) x.old.unabsorbed,
   instructionIf history "Match the same qualified activity.",amountIf (ok && history) x.old.unabsorbed,
   reviewIf (x.old.beginningYear < 1987 && x.old.earlierLawAdmitsDeficit.isNone)
       "Confirm pre-1987 eligibility under former numbering and the applicable 1962 or 1982 cutoff.",
   amountIf (ok && history) x.incomeSameActivityAfterCap,
   category .sales,category .services,category .insuranceOrPassive,category .financialPassive,
   offset (fun o => min o.currentHistoryShare o.originalHistoryShare),
   offset OperatingOffset.currentHistoryShare,offset OperatingOffset.originalHistoryShare,
   category .insuranceOrPassive,category .financialPassive,
   instructionIf x.sameCountryElectionAllAffiliates "Review former insurance election and consent to revoke.",
   instructionIf x.sameCountryElectionAllAffiliates "All foreign affiliates in the modified more-than-half group.",
   offset OperatingOffset.electedChainTaken,amountIf (ok && chain) x.chain.available,
   instructionIf (chain && x.chain.ownsOtherThroughout) "Complete downstream ownership apart from qualifying shares.",
   instructionIf (chain && x.chain.otherOwnsThroughout) "Complete upstream ownership apart from qualifying shares.",
   offset (fun o => o.beforeDeficit-o.historicTaken-o.electedChainTaken),
   offset (·.account.restored) ++ offset OperatingOffset.recaptureClose,
   n e ++ instructionIf ok "Disregard §312(n)(4)–(6) subject to the previous-distribution exception.",
   n x.from901jDirectAndViaOthers]
end TaxLaw.CorporateEarningsLaw
