import TaxLaw.AssessmentAgencyCuts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def fresnoFloodReduction (q : Bool × Nat × Nat) : List Finding :=
  let first := q.1 && q.2.1 == 2007
  [amountIf first (q.2.2-633000) ++ instructionIf first "Decrease Fresno Metropolitan Flood Control ERAF prior allocation by 633000 dollars.",
   instructionIf first "Debit only schools and education offices. Preserve college allocation.",
   instructionIf (q.1 && q.2.1 >= 2008) "Carry adjustment in section 96.1.",
   instructionIf (q.1 && q.2.1 >= 2007) "Do not increase any district's section 97.2 cut because of relief."]

structure EquityCountyClaim where
  year : Nat
  statewideRankLow2006 : Nat
  countywide : Nat
  subcounty : Nat
  allocatedToCounty : Nat
  available : Nat
  eligibleDistrict : Bool
  ordinarySchoolAllocation : Nat
  allNonexcessSchoolAllocations : Nat
  deriving Repr, ToJson, FromJson

def rankEquity (q : EquityCountyClaim) : List Finding :=
  let eligible := q.statewideRankLow2006 == 2
  let ready := eligible && q.year >= 2011
  let equity := if q.year == 2011 then 100000 else 200000
  let short := equity-q.available
  [instructionIf ready "Apply county equity adjustment for this year.",
   amountIf ready equity ++ instructionIf ready "Increase county allocation.",
   amountIf ready (min equity q.available) ++ instructionIf ready "Decrease ERAF.",
   amountIf ready short ++ shareIf (ready && q.eligibleDistrict) (short*q.ordinarySchoolAllocation) q.allNonexcessSchoolAllocations ++ amountIf (ready && !q.eligibleDistrict) 0,
   instructionIf ready "ERAF reduction hits school and county office shares only. Preserve college shares.",
   instructionIf true "Use county and equity definitions.",
   ratioIf eligible q.allocatedToCounty (q.countywide+q.subcounty) ++ instructionIf eligible "Second-lowest 2006–07 county receipt percentage.",
   amountIf true q.countywide,
   amountIf true q.subcounty,
   amountIf ready equity,
   instructionIf ready "Exclude from ordinary and growth bases."]
end TaxLaw.CorporateEarningsLaw
