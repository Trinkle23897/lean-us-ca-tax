import TaxLaw.CityPermit
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
inductive PollRule where
  | earmarked | general | bothThirds | byUse
def under (r : PollRule) (m : Measure) :=
  if !m.qualifiedVotingInProperAreaAfterApproval || !m.conformingOrdinanceOtherThanRateAndVotesAndPlan then false
  else match r with
    | .earmarked => majority m.governingAll && superVote m.electorate
    | .general => superVote m.governingAll && majority m.electorate
    | .bothThirds => superVote m.governingAll && superVote m.electorate
    | .byUse => superVote m.governingAll && if m.specificPurpose then superVote m.electorate else majority m.electorate
structure Municipality where
  actor : String
  measure : Measure
  requiredUseAndOrdinanceTermsConfirmed : Bool
  avalonUnapprovedTaxesResubmittedBeforeVote : Bool
  year : Nat
def suitable (x : Municipality) := x.requiredUseAndOrdinanceTermsConfirmed &&
   (x.actor != "Avalon" || x.avalonUnapprovedTaxesResubmittedBeforeVote) &&
   Local.capOK (x.measure.earlierCountedPPM+x.measure.proposedPPM)
def authorize (actors : List String) (whereUsed : String) (rateOK : Nat → Bool) (p : PollRule) :=
  direct (fun x : Municipality => actors.contains x.actor && suitable x &&
    rateOK x.measure.proposedPPM && under p x.measure)
    (fun x => (x.measure.proposedPPM,whereUsed))
def mun7286_20 : Article "CA:7286.20" :=
  ⟨authorize ["Calexico"] "Heffernan Memorial Hospital District" (fun n => [5000].contains n) .earmarked⟩
def mun7286_25 : Article "CA:7286.25" :=
  ⟨authorize ["Avalon"] "Avalon Municipal Hospital and Clinic" (fun n => [5000].contains n) .earmarked⟩
def mun7286_43 : Article "CA:7286.43" :=
  ⟨authorize ["Fresno Zoo Authority"] "Zoo facilities and related county purposes" (fun n => [1000].contains n) .bothThirds⟩
def mun7286_44 : Article "CA:7286.44" :=
  ⟨authorize ["Visalia"] "Public safety, fire and law enforcement" (fun n => [2500].contains n) .earmarked⟩
def mun7286_45 : Article "CA:7286.45" :=
  ⟨authorize ["Clearlake"] "GC30052 public safety" (fun n => [2500,5000].contains n) .earmarked⟩
def mun7286_52 : Article "CA:7286.52" :=
  ⟨authorize ["Woodland"] "Conforming tax" (fun n => [2500,5000].contains n) .general⟩
def mun7286_60 : Article "CA:7286.60" :=
  ⟨authorize ["Truckee"] "Street and road repair, replacement or construction" (fun n => [5000].contains n) .earmarked⟩
def mun7286_70 : Article "CA:7286.70" :=
  ⟨authorize ["Placerville"] "Ordinance-defined police services supplementing 1997-98 level" (fun n => [1250,2500].contains n) .earmarked⟩
def mun7286_75 : Article "CA:7286.75" :=
  ⟨authorize ["West Sacramento"] "Uses in ordinance" (fun n => [2500,5000].contains n) .byUse⟩
def mun7286_80 : Article "CA:7286.80" :=
  ⟨authorize ["Sebastopol"] "General revenue" (fun n => [1250].contains n) .general⟩
def mun7290 : Article "CA:7290" :=
  ⟨authorize ["Davis"] "Uses in ordinance" (fun n => [2500,5000].contains n) .byUse⟩
def restricted (who : String) := onFacts (fun netProceeds : Nat => (who,netProceeds))
def hospital : Article "CA:7286.21" := ⟨restricted "Only Heffernan Memorial Hospital District"⟩
def clinic : Article "CA:7286.26" := ⟨restricted "Only Avalon Municipal Hospital and Clinic"⟩
def roads : Article "CA:7286.24" :=
  ⟨authorize ["Clearlake","Fort Bragg","Point Arena","Ukiah","Willits"]
    "Only road maintenance, repair, replacement, construction or reconstruction"
    (fun n => n > 0 && n ≤ 10000 && n % 2500 == 0) .earmarked⟩
def clovis : Article "CA:7286.48" :=
  ⟨authorize ["Clovis"] "Police and fire facilities, furnishings and equipment"
     (fun n => n > 0 && n ≤ 3000) .earmarked⟩
def bragg : Article "CA:7286.50" :=
  ⟨asRule ⟨(fun x : Municipality => x.actor == "Fort Bragg" && suitable x &&
      [2500,5000].contains x.measure.proposedPPM && under .earmarked x.measure),
     fun x => x.year ≥ 2002,fun x => (x.measure.proposedPPM,"Streets and roads"),
     fun _ => (0,"Tax ceased. Unspent proceeds still restricted.")⟩⟩
def oldMeasureH : Article "CA:7286.40" :=
  ⟨direct (fun validUnrepealedLAAndRate : Bool × Nat =>
    validUnrepealedLAAndRate.1 && Local.capOK (validUnrepealedLAAndRate.2+2500))
    (fun _ => ("§7270 administration and collection from October 1, 2017",2500))⟩
structure Spending where
  measure : Measure
  authorizedCountyCorrectPurposeAndAllPeriodsBalloted : Bool
  monthsProposed : Nat
  supplementsExisting : Bool
  inLieuOfSamePurpose7285_5 : Bool
def spendingBase (x : Spending) :=
  x.authorizedCountyCorrectPurposeAndAllPeriodsBalloted && x.measure.conformingOrdinanceOtherThanRateAndVotesAndPlan &&
  x.monthsProposed > 0 && x.measure.qualifiedVotingInProperAreaAfterApproval &&
  [1250,2500].contains x.measure.proposedPPM
def libraries : Article "CA:7286.55" :=
  ⟨direct (fun x : Spending => spendingBase x && x.monthsProposed ≤ 120 && x.measure.proposedPPM == 1250)
    (fun _ => "San Joaquin County library programs and operations, with GC approval")⟩
def libraryPlan : Article "CA:7286.59" :=
  ⟨direct (fun x : Spending => spendingBase x && x.supplementsExisting && x.monthsProposed ≤ 192 &&
    x.inLieuOfSamePurpose7285_5 && superVote x.measure.electorate && x.measure.describesSpecificProjects)
    (fun x => ("Supplement county public libraries",x.measure.proposedPPM))⟩
def parks : Article "CA:7286.90" :=
  ⟨direct (fun x : Spending => spendingBase x && x.inLieuOfSamePurpose7285_5 &&
      under .bothThirds x.measure && x.measure.describesSpecificProjects)
    (fun x => ("Only San Mateo park and recreation purposes",x.measure.proposedPPM))⟩
end TaxLaw.Levy
