import TaxLaw.CheckCorporateLaterTaxYears
import TaxLaw.TemporaryProductionStages

namespace TaxLaw.CheckCorporate.GamesStudio
open Lean StatutoryCheck StateCreditLaw

inductive Request where
  | creditFor2025 (taxYearStart : California.Date)
  | laterTreatmentOfLeaseSignedIn2025 (taxYearStart : California.Date) (x : Alternative)
  deriving Repr, ToJson, FromJson

def terms := "核实 2025 年租约、2026–31 年起的后续抵免税年、转租和制作季期间及棚数"

def laterSeason (d : California.Date) (x : Alternative) :=
  salesYear x.originalLease && d.valid && 20260101 ≤ d.stamp && d.stamp < 20320101

def LaterEffect (x : Alternative) (v : StudioRelief) :=
  possibleDates x ∧
  (v.submitEvidenceAndMeetKOnAlternative ↔ properLocation x) ∧
  (v.treatedAsCertifiedLocation ↔ v.submitEvidenceAndMeetKOnAlternative ∧ x.evidenceSubmitted ∧
      x.firstSeasonAllowedByCFC ∧ x.compliantOnAlternative) ∧
  v.precludedEquivalentStages = (if v.treatedAsCertifiedLocation ∧ continuingSeries x ∧ x.earnsCreditAndStillClaimsBenefit
      then x.equivalentStages else 0) ∧
  v.extendFiveYearCertificateByDays = (if x.originalCertified ∧ x.CFCfoundGamesAssociation
      then civilDay x.term.stopExclusive - civilDay x.term.start else 0)

def evaluate : Request → Outcome StudioRelief
  | .creditFor2025 d => requireFacts (salesYear d) LaterYears.gap .outside
  | .laterTreatmentOfLeaseSignedIn2025 d x =>
    requireFacts (laterSeason d x) terms (finding terms (substituteStages x))

def Transition : Request → Outcome StudioRelief → Prop
  | .creditFor2025 d, y => Supported (salesYear d) LaterYears.gap
      (¬LaterYears.Allows .gamesStage d ∧ y = .outside) y
  | .laterTreatmentOfLeaseSignedIn2025 d x, y => Supported (salesYear x.originalLease ∧ d.valid ∧ LaterYears.Allows .gamesStage d ∧ d.stamp < 20320101) terms
      (Finding terms (LaterEffect x) y) y

theorem lease_and_claim (x : Request) (y : Outcome StudioRelief) :
    evaluate x = y ↔ Transition x y := by
  cases x with
  | creditFor2025 d =>
    have := LaterYears.tax_year_begins .gamesStage d
    unfold evaluate Transition Supported requireFacts
    grind
  | laterTreatmentOfLeaseSignedIn2025 d x =>
    apply supported (by simp [laterSeason,LaterYears.Allows,and_assoc])
    exact found (displaced_season x) y

def priorLease (afterTerm : Bool) :=
  {alternateStage afterTerm with originalLease := ⟨2025,11,1⟩}

def alternative := rule Transition evaluate lease_and_claim
  (.laterTreatmentOfLeaseSignedIn2025 ⟨2028,1,1⟩ (priorLease true))

theorem duration_and_prior_lease :
   evaluate (.creditFor2025 ⟨2025,12,31⟩) = .outside ∧
   evaluate (.laterTreatmentOfLeaseSignedIn2025 ⟨2028,1,1⟩ (priorLease false)) = .ordinary ⟨true,true,0,92⟩ ∧
   evaluate (.laterTreatmentOfLeaseSignedIn2025 ⟨2028,1,1⟩ (priorLease true)) = .ordinary ⟨true,true,2,92⟩ := by
  decide +kernel
end TaxLaw.CheckCorporate.GamesStudio
