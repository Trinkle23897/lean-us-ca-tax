import TaxLaw.CountyPeriods
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
-- Ordinary case with no extension, litigation or other tolling.
-- The first clock is measured from filing, the second from close of
-- the window. A one-sided factual finding is sent for review.
structure OpenCase where
 application : Application
 coversBaseYear : Bool
 valueInOpinion : Nat
 asOf : Date
 heardWithinTwoYears : Bool
 finalWithinTwoYears : Bool
 extensionOrConsolidation : Bool
 incompleteResponse : Bool
 directLitigation : Bool
 appealAgainst5311OrItsPenalty : Bool
 noAdditionalTollOrSpecialCircumstances : Bool
 deriving Repr,ToJson,FromJson
structure DefaultOutcome where
 hearingClock : Date
 closeClock : Date
 valueRequiredByDelay : Bool
 valueReadyForRoll : Option Nat
 continuesUntilFinal : Bool
 refundClaim : Bool
 deriving Repr,ToJson,DecidableEq
def waited (q : OpenCase) (clock : Date) :=
 q.asOf.stamp>clock.stamp && !q.heardWithinTwoYears && !q.finalWithinTwoYears &&
 !q.extensionOrConsolidation && !q.incompleteResponse && !q.directLitigation
theorem unfinished_response (q : OpenCase) (d : Date) (h : q.incompleteResponse) :
 waited q d = false := by simp [waited,h]
def delayed (x : OpenCase) : Except String DefaultOutcome := do
 let q := x.application
 let a ← filing q
 if !x.noAdditionalTollOrSpecialCircumstances || x.appealAgainst5311OrItsPenalty ||
    !a.eligibleThroughReportedPath || !a.throughInitial || q.route != .annual ||
    !x.asOf.valid || x.heardWithinTwoYears != x.finalWithinTwoYears then
  throw "需核对听证、最终决定、法定权限、延期、合并及其他时效。这里只算普通期限内申请。"
 let first := months q.filed 24
 let last := months a.principalDeadline 24
 let required := waited x first
 let ready := required && x.asOf.stamp > last.stamp
 return ⟨first,last,required,if ready then some x.valueInOpinion else none,
          ready && x.coversBaseYear,a.refundClaim⟩
def stall (m : Nat) : OpenCase :=
 ⟨{countyCase "Alameda" 31 with filed:=⟨2025,7,9⟩},true,630000,⟨2027,m,16⟩,
  false,false,false,false,false,false,true⟩
def delayRule : Article "CA:1604" := ⟨onFacts delayed⟩
-- Specific optional filing route in §1603(d).
def alternativeRequest (resolution complete didNotGiveFull requested51 : Bool)
    (req response filed : Date) :=
 resolution && complete && didNotGiveFull && requested51 && req.valid2025 &&
 req.stamp≤20250315 && response.valid2025 && response.stamp≥20250901 &&
 filed.valid2025 && filed.stamp≥response.stamp && civilDay filed≤civilDay response+60
end TaxLaw.CountyEqualization
