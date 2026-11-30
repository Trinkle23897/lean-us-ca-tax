import TaxLaw.TemporaryProductionStages
import TaxLaw.SoundstageSeason
import TaxLaw.CreditAssignments
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

def filmLLCRelief (x : SingleLLC) : List Finding :=
  let ok := protectAssignment x
  let protect := ok == some true
  [amountIf protect x.assignedAndClaimed ++ reviewIf ok.isNone "Verify effective date of return.",
   instructionIf protect "Disregarded company qualification alone cannot defeat assignment.",
   instructionIf protect "No excess over company tax needed.",
   instructionIf x.disregardedAndProperOwnerOrAffiliate "Apply §23685, §23695 or January 1, 2025 §23698 affiliate rules.",
   dateIf (x.timelyFiled && x.yearBegan.valid && x.yearBegan.stamp ≤ 20250101) x.yearBegan]

def billForStudioLLC (day : Nat) : SingleLLC := ⟨.third,175000,⟨2025,1,day⟩,true,true,true⟩

structure StudioSeason where
  facility : CertifiedStudio
  request : Season
  alternative : Option Alternative
  operatingPayroll : Nat
  deriving Repr, ToJson, FromJson

def studioSeasonCredit (x : StudioSeason) : Option (Nat × Nat × Nat) := do
  let s := x.request
  guard (0 < studioPeriod x.facility)
  if let some a := x.alternative then
    let swap ← substituteStages a
    guard swap.treatedAsCertifiedLocation
  stageAward s

def substituteCreditRows (x : StudioSeason) : List Finding :=
  let a := x.alternative
  let result := a.bind substituteStages
  let allowed := result.any (·.treatedAsCertifiedLocation)
  let credit := (studioSeasonCredit x).filter (fun _ => allowed)
  let yes := instructionIf allowed
  [yes "Treat displaced season on qualified alternative as filmed at certified studio." ++
     optionalAmount (credit.map (·.2.2)) ++ reviewIf credit.isNone "Check lease and season, CFC approval and §23698(k) production conditions.",
   instructionIf true "Use replacement studio definitions.",
   countIf (a.any (·.originalCertified)) (studioPeriod x.facility),
   instructionIf (a.any (·.californiaAlternativeUsedDuringTerm)) "California alternative used during qualified lease.",
   instructionIf (a.any gamesLease) "Certified stage subleased to CFC-determined Los Angeles Games organization.",
   yes "CFC has sole discretion on evidence submitted.",
   countIf result.isSome ((result.map (·.precludedEquivalentStages)).getD 0) ++
     instructionIf (allowed && a.any continuingSeries) "Suspend equivalent original stages while credit benefit continues.",
   countIf result.isSome ((result.map (·.extendFiveYearCertificateByDays)).getD 0),
   instructionIf (result.any (·.submitEvidenceAndMeetKOnAlternative)) "Meet subdivision (k) requirements at substitute location."]

def displacedLocation (later : Bool) : StudioSeason :=
  ⟨studioCase,episode 2028 9000,some (alternateStage later),1450000⟩

theorem transfer_day_inclusive :
    protectAssignment (billForStudioLLC 1) = some true ∧
    protectAssignment (billForStudioLLC 2) = some false := by decide +kernel

theorem later_season_holds_original :
    ((displacedLocation false).alternative.bind substituteStages).map (·.precludedEquivalentStages) = some 0 ∧
    ((displacedLocation true).alternative.bind substituteStages).map (·.precludedEquivalentStages) = some 2 ∧
    (studioSeasonCredit (displacedLocation true)).map (·.2.2) = some 8900000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
