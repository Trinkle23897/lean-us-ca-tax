import TaxLaw.CaliforniaReturnScope
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure BoardRetroactivity where
  part : RevenuePart
  regulationInsteadOfRulingOrDetermination : Bool
  californiaStatuteEnacted : Date
  conformingFederalTemporaryOrFinalFiling : Option Date
  issued : Date
  publicSubstantialNotice : Option Date
  taxYearEnd : Date
  directedToPreventAbuse : Bool
  directedToCureProceduralDefect : Bool
  ftbPoliciesPracticesOrProcedures : Bool
  supersedingLegislativeGrantExercised : Bool
  taxpayerElectionAuthorized : Bool
  taxpayerElected : Bool
  deriving Repr, ToJson, FromJson
def retroactivityDates (q : BoardRetroactivity) : Examination.RuleDates :=
  ⟨q.californiaStatuteEnacted,q.issued,q.issued,none,q.publicSubstantialNotice,q.taxYearEnd,
    q.directedToPreventAbuse || q.directedToCureProceduralDefect,q.ftbPoliciesPracticesOrProcedures,
    q.supersedingLegislativeGrantExercised,q.taxpayerElectionAuthorized && q.taxpayerElected⟩
def checkRegulation (q : BoardRetroactivity) :=
  q.part != .other && q.regulationInsteadOfRulingOrDetermination && q.californiaStatuteEnacted.valid &&
    q.californiaStatuteEnacted.year ≥ 1998 && q.issued.valid && q.issued.stamp ≥ q.californiaStatuteEnacted.stamp &&
    q.taxYearEnd.valid &&
    q.conformingFederalTemporaryOrFinalFiling.all Date.valid && q.publicSubstantialNotice.all Date.valid
def retroactiveBar (q : BoardRetroactivity) :=
  if checkRegulation q then TaxableYear.stateBar (retroactivityDates q) q.conformingFederalTemporaryOrFinalFiling else none
def retroactivityRows (src : String) (q : BoardRetroactivity) : Plan Effect :=
  let ok := checkRegulation q
  let enactment := ok && TaxableYear.in24 q.californiaStatuteEnacted q.issued
  let federal := ok && q.conformingFederalTemporaryOrFinalFiling.any (fun f => TaxableYear.in24 f q.issued)
  let barred := retroactiveBar q
  let row := directRow
  ⟨src,[
    row (q.part != .other) "FTB prescribes necessary enforcement rules and may limit retroactivity of rulings, judicial decisions and other nonregulatory determinations.",
    row (barred == some true) "Regulation barred for this taxable year ending before substantial public notice." ++
      row (barred == some false) "The public-notice limitation does not exclude this tax year." ++
      [clause (q.regulationInsteadOfRulingOrDetermination && q.part != .other && barred.isNone) False
        (.review "Check applicable statutory version, dates and public notice.")],
    row (enactment || federal) "Timing exception to the public-notice limit.",
    row enactment "Issued within 24 months of enactment.",
    row federal "Issued within 24 months of Federal Register filing of conforming temporary or final rules.",
    row (ok && q.directedToPreventAbuse) "Retroactivity directed to prevent abuse.",
    row (ok && q.directedToCureProceduralDefect) "Retroactivity directed to correct a prior procedural defect.",
    row (ok && q.ftbPoliciesPracticesOrProcedures) "FTB internal policy, practice or procedure exception.",
    row (ok && q.supersedingLegislativeGrantExercised) "Apply superseding legislative authority on effective date.",
    row (ok && q.taxpayerElectionAuthorized) "FTB authorizes an early application election by the taxpayer.",
    row ok "Amendments apply to regulations for statutory provisions enacted since January 1, 1998."]⟩
def stateRegulationCase : BoardRetroactivity :=
  ⟨.rights,true,⟨2020,1,1⟩,some ⟨2023,5,1⟩,⟨2025,5,1⟩,some ⟨2025,1,1⟩,⟨2024,12,31⟩,false,false,false,false,true,false⟩
theorem month_24_and_election :
    let late := {stateRegulationCase with issued := ⟨2025,5,2⟩}
    retroactiveBar stateRegulationCase = some false ∧ retroactiveBar late = some true ∧
    retroactiveBar {late with taxpayerElected := true} = some false ∧
    retroactiveBar {late with taxYearEnd := ⟨2025,1,1⟩} = some false := by decide +kernel

structure FederalChangeReport where
  changeYear : Nat
  laterChangeEnacted : Option Date
  signedByPresident : Option Date
  billIntroducedChanging17024_5 : Bool
  billAmended : Bool
  deriving Repr, ToJson, FromJson
def lateFederalChange (p : FederalChangeReport) :=
  p.laterChangeEnacted.any (fun d => d.valid && d.year == p.changeYear && d.stamp > p.changeYear*10000+915)
def federalChangesDue (p : FederalChangeReport) : Option Date := do
  guard (p.laterChangeEnacted.all (fun d => d.valid && d.year == p.changeYear))
  if lateFederalChange p then
    let d ← p.signedByPresident
    guard (d.valid && d.year == p.changeYear)
    return California.Statute.plusDays 120 d
  return ⟨p.changeYear+1,1,10⟩
def legislativeConformityRows (src : String) (p : FederalChangeReport) : Plan Effect :=
  let date := federalChangesDue p
  let late := lateFederalChange p
  let byDate := fun b => [clause (b && date.isSome) False (Effect.deadline (date.getD ⟨p.changeYear+1,1,10⟩))]
  ⟨src,[
    directRow true "FTB reports all prior-year IRC changes and, to the extent possible, each conformity revenue estimate to the Legislature." ++ byDate (!late),
    directRow late "Late enactment substitutes 120 days after presidential signature." ++ byDate late ++
      [clause date.isNone False (.review "Check year of enactment and presidential signature.")],
    directRow true "Make the report public.",
    directRow true "Intended public hearing by each house's policy committee.",
    directRow p.billIntroducedChanging17024_5 "Analyze all automatic conformity changes, make analysis public and submit for each house's journal. Legislative Counsel digest must identify preparation and publication." ++
      directRow (p.billIntroducedChanging17024_5 && p.billAmended) "Immediately update and supplement the analysis."]⟩
def statutoryChangeExample : FederalChangeReport := ⟨2025,some ⟨2025,9,16⟩,some ⟨2025,9,16⟩,true,true⟩
set_option maxRecDepth 5000 in
theorem september_report_trigger :
    federalChangesDue statutoryChangeExample = some ⟨2026,1,14⟩ ∧
      federalChangesDue {statutoryChangeExample with laterChangeEnacted := some ⟨2025,9,15⟩} = some ⟨2026,1,10⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
