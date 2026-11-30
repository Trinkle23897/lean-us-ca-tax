import TaxLaw.AfterTakingAndFire
import TaxLaw.ReplacementPropertyValues

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

def receivingCountyRules (q : Replacement.Disaster) : List Finding :=
  let answer := ReplacementLaw.crossCounty q
  let valid := answer.isSome
  let granted := answer.any (·.grant)
  let d := q.disaster
  let price := Replacement.prior q
  let pct := ReplacementLaw.rateOn false (d,q.replacement)
  let band := fun (p : Nat) => centsIf (valid && pct == some p) (p*price)
  let rule := instructionIf true
  [centsIf granted ((answer.map (·.newBaseCents)).getD 0) ++ instructionIf (valid && !granted) "No cross-county transfer." ++ reviewIf (!valid) "Verify damages, separate county, 2025 replacement and chronology.",
   amountIf granted q.originalAdjustedBaseThroughReplacement ++ rule "Preserve base years. Factor original through replacement even after disposition.",
   rule "Apply section definitions.",
   rule "Consult cities, districts, schools and community colleges receiving annual property tax allocations.",
   instructionIf q.individualOwners "Owners qualifying as claimants.",
   instructionIf (q.bothPrincipalResidences && !q.preownedPortion) "Comparable personal residence.",
   instructionIf q.receivingOrdinanceAfterConsultation "Receiving county ordinance after noticed hearing and reasonable participation opportunity.",
   instructionIf q.damage.eligibleEmergency "Governor-declared area.",
   centsIf (valid && pct.isSome) (Replacement.ceilingCents q),
   band 105,
   band 110,
   band 115,
   dateIf valid q.replacement ++ rule "Later purchase or construction completion.",
   amountIf valid price ++ rule "Fair valuation before damage under §110.1.",
   amountIf valid q.comparableValue,
   rule "Include owned and occupied original dwelling and reasonable lot, qualifying lease or land contract. Treat each unit separately.",
   instructionIf q.individualOwners "Natural persons with qualifying title.",
   instructionIf q.preownedPortion "Reject if any replacement interest preowned before disaster." ++ rule "Apply same homesite and separate-unit rules.",
   instructionIf (Realty.victim q.damage) "Loss over half of land or improvements separately including permanent access loss.",
   instructionIf granted "Reassess original at full cash value, keep base and deny later §70(c).",
   instructionIf q.titledToOriginalOwnersInCA "Original owners take replacement title. Exclude ordinary entity interests.",
   dateIf valid (ISO.afterMonths q.replacement 36) ++ rule "Claim deadline no earlier than January 1, 1996.",
   instructionIf granted "Cancel or refund excess tax.",
   instructionIf (d.stamp >= 19911020) "1991–92 forward for qualifying disaster dates.",
   rule "Apply amendments from 2012–13 lien."]

def displacedByHazard (q : Replacement.Contamination) : List Finding :=
  let d := q.transferred
  let t := q.acquiredOrCompleted
  let answer := ReplacementLaw.exposed q
  let valid := answer.isSome
  let granted := (answer.bind id).isSome
  let rate := ReplacementLaw.rateOn true (d,t)
  let ceiling := fun (pct : Nat) => centsIf (valid && rate == some pct) (pct*q.originalUncontaminatedCash)
  let rule := instructionIf true
  [amountIf granted q.originalAdjustedToAcquisition ++ instructionIf (valid && !granted) "No transfer under contamination rule." ++ reviewIf (!valid) "Verify hazard chronology and dates. BOE Handbook 401 requires replacement after transfer.",
   optionalDate (if q.sameCounty then none else q.receivingResolutionEffectiveOn) ++ rule "Other county must authorize. Retroactive date no earlier than November 3, 1998.",
   dateIf valid (ISO.afterMonths d 60),
   dateIf valid d ++ rule "Determine new original base on transfer.",
   rule "Require qualifying disposition.",
   rule "Original reappraised for change of ownership.",
   rule "Alternatively original receives qualifying replacement base under §§69, 69.3, 69.4, 69.5 or 69.6.",
   instructionIf q.received74_7orSigned63_1or63_2 "Deny competing transfer.",
   rule "No §74.7 recovery relief.",
   rule "No signed §63.1 or §63.2 claim.",
   rule "Apply contamination definitions.",
   instructionIf q.originalOwnerAndQualifiedUnderXIIIA "Eligible original property.",
   ratioIf (valid && rate.isSome) (rate.getD 0) 100,
   ceiling 105,
   ceiling 110,
   ceiling 115,
   ceiling 120,
   ceiling 125,
   dateIf valid t ++ rule "For combined events use later acquisition or completion.",
   amountIf valid q.originalAdjustedToAcquisition ++ rule "Keep original base years, indexing even after transfer.",
   amountIf valid q.replacementCash ++ rule "Include land and completed improvements.",
   amountIf valid q.originalUncontaminatedCash,
   instructionIf q.originalOwnerAndQualifiedUnderXIIIA "Verify claimant and rebut any participation presumption.",
   instructionIf q.sameUse "Similar utility and function by actual or intended use.",
   dateIf valid (ISO.afterMonths t 36),
   rule "Submit both required proofs to assessor.",
   instructionIf (!q.participatedOrPresumptionStands) "Substantiate lack of participation or acquiescence and relevant relationships.",
   instructionIf q.proofOfDesignationByStateOrFederalAgency "State or federal hazard or cleanup-site designation.",
   rule "BOE designs claim form.",
   dateIf granted t ++ instructionIf granted "Apply adjusted replacement value.",
   instructionIf granted "Cancel or refund excess levy.",
   rule "Apply chapter 3.5 adjustments overriding §75.10 within authorized relief.",
   dateIf (valid && t.stamp >= 19950101) t]

def yearThreeOutOfCounty (price : Nat) := Replacement.fireSample false price
def toxicSalePrice (price : Nat) := { ReplacementLaw.formerSite with replacementCash := price }

theorem last_year_inclusive_ceiling_depends_on_hazard :
    (ReplacementLaw.crossCounty (yearThreeOutOfCounty 1150000)).map (·.grant) = some true ∧
    (ReplacementLaw.crossCounty (yearThreeOutOfCounty 1150001)).map (·.grant) = some false ∧
    ((ReplacementLaw.exposed (toxicSalePrice 150000)).bind id).isSome = true ∧
    ((ReplacementLaw.exposed (toxicSalePrice 150001)).bind id).isSome = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
