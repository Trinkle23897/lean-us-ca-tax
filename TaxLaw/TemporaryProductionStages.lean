import TaxLaw.SoundstageSeason
namespace TaxLaw.StateCreditLaw
open Lean
open California (Date)
structure Interval where
   start : Date
   stopExclusive : Date
   deriving Repr,ToJson,FromJson

def dated (q : Interval) := q.start.valid && q.stopExclusive.valid && q.start.stamp<q.stopExclusive.stamp

structure Alternative where
   originalCertified : Bool
   originalLease : Date
   term : Interval
   seasonPeriod : Interval
   CFCfoundGamesAssociation : Bool
   unavailableBySublease : Bool
   qualifiedFilmAndTenant : Bool
   equivalentStages : Nat
   evidenceSubmitted : Bool
   firstSeasonAllowedByCFC : Bool
   californiaAlternativeUsedDuringTerm : Bool
   laterTVSeasonSamePlace : Bool
   compliantOnAlternative : Bool
   earnsCreditAndStillClaimsBenefit : Bool
   deriving Repr,ToJson,FromJson

def possibleDates (x : Alternative) :=
  x.originalLease.valid && dated x.term && dated x.seasonPeriod &&
  x.originalLease.stamp≤x.term.start.stamp && x.equivalentStages>0
def gamesLease (x : Alternative) := x.originalCertified && x.CFCfoundGamesAssociation
def seasonsMeet (x : Alternative) :=
  x.seasonPeriod.start.stamp<x.term.stopExclusive.stamp && x.term.start.stamp<x.seasonPeriod.stopExclusive.stamp
def displaced (x : Alternative) :=
   gamesLease x && x.originalLease.stamp≤20260901 && x.unavailableBySublease &&
   x.qualifiedFilmAndTenant && x.californiaAlternativeUsedDuringTerm
def continuingSeries (x : Alternative) :=
   x.seasonPeriod.start.stamp≥x.term.stopExclusive.stamp && x.laterTVSeasonSamePlace

structure StudioRelief where
  submitEvidenceAndMeetKOnAlternative : Bool
  treatedAsCertifiedLocation : Bool
  precludedEquivalentStages : Nat
  extendFiveYearCertificateByDays : Nat
  deriving DecidableEq,Repr,ToJson

def substituteStages (x : Alternative) : Option StudioRelief :=
   if !possibleDates x then none else
     let claim := displaced x && (seasonsMeet x || continuingSeries x)
     let can := claim && x.evidenceSubmitted && x.firstSeasonAllowedByCFC && x.compliantOnAlternative
     let transfer := can && continuingSeries x && x.earnsCreditAndStillClaimsBenefit
     let extension := if gamesLease x then civilDay x.term.stopExclusive-civilDay x.term.start else 0
     some ⟨claim,can,if transfer then x.equivalentStages else 0,extension⟩

def properLocation (x : Alternative) : Prop :=
   x.originalCertified ∧ x.CFCfoundGamesAssociation ∧ x.qualifiedFilmAndTenant ∧
   x.originalLease.stamp≤20260901 ∧ x.unavailableBySublease ∧ x.californiaAlternativeUsedDuringTerm ∧
   ((x.term.start.stamp<x.seasonPeriod.stopExclusive.stamp ∧ x.seasonPeriod.start.stamp<x.term.stopExclusive.stamp) ∨
      (x.term.stopExclusive.stamp≤x.seasonPeriod.start.stamp ∧ x.laterTVSeasonSamePlace))

theorem displaced_season (x : Alternative) (v : StudioRelief) :
   substituteStages x=some v ↔ possibleDates x ∧
   (v.submitEvidenceAndMeetKOnAlternative ↔ properLocation x) ∧
   (v.treatedAsCertifiedLocation ↔ v.submitEvidenceAndMeetKOnAlternative ∧ x.evidenceSubmitted ∧
       x.firstSeasonAllowedByCFC ∧ x.compliantOnAlternative) ∧
   v.precludedEquivalentStages=(if v.treatedAsCertifiedLocation ∧ continuingSeries x ∧ x.earnsCreditAndStillClaimsBenefit
       then x.equivalentStages else 0) ∧
   v.extendFiveYearCertificateByDays=(if x.originalCertified ∧ x.CFCfoundGamesAssociation
       then civilDay x.term.stopExclusive-civilDay x.term.start else 0) := by
   have base : (displaced x && (seasonsMeet x || continuingSeries x)) ↔ properLocation x := by
     simp [displaced,seasonsMeet,continuingSeries,gamesLease,properLocation,and_assoc];grind
   rw [←base]
   cases v with
   | mk s t n d =>
      by_cases h : possibleDates x
      · simp only [substituteStages,h,Bool.not_true,Bool.false_eq_true,ite_false,
                     Option.some.injEq,StudioRelief.mk.injEq,true_and]
        rw [Bool.eq_iff_iff (b:=s),Bool.eq_iff_iff (b:=t)]
        simp [gamesLease,and_assoc];grind
      · simp [substituteStages,h]

def alternateStage (later : Bool) : Alternative :=
  let term := Interval.mk ⟨2028,6,1⟩ ⟨2028,9,1⟩
  let season := Interval.mk (if later then ⟨2028,9,1⟩ else ⟨2028,8,31⟩) ⟨2028,12,1⟩
  ⟨true,⟨2026,9,1⟩,term,season,true,true,true,2,true,true,true,later,true,true⟩
end TaxLaw.StateCreditLaw
