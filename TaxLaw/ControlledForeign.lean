import TaxLaw.VirginReturn
namespace TaxLaw.Overseas
open Lean SourceReading Markets
open California (Date)

-- Separate, overlapping attribution does not create extra votes.
-- US group values are unions of covered interests on one date.
structure Equity where
  vote : Fraction
  value : Fraction
  deriving Repr, ToJson, FromJson
def shareOK (v : Equity) := v.vote.valid && v.value.valid
def meetsOne (v : Equity) (f : Fraction → Bool) := shareOK v && (f v.vote || f v.value)
def ownsTenth (v : Equity) := meetsOne v (fun p => 10*p.owned ≥ p.total)
def controlled (v : Equity) := meetsOne v (fun p => 2*p.owned > p.total)
def insuranceAny (v : Equity) := meetsOne v (fun p => 4*p.owned ≥ p.total)
def specialPremiums (v : Equity) (unsheltered : Fraction) :=
  meetsOne v (fun p => 4*p.owned > p.total) && unsheltered.valid &&
    4*unsheltered.owned > 3*unsheltered.total
def groupStatus : Article "US:957" :=
  ⟨direct (fun _ : List Equity × Fraction => true)
     (fun (days,unprotected) =>
      (days.any controlled,days.any (fun v => controlled v || specialPremiums v unprotected)))⟩

-- A single foreign entity chain under §958(a), multiplied without
-- rounding. Constructive §958(b) is for status tests, not inclusion.
def chain : List Fraction → Fraction
  | [] => ⟨1,1⟩
  | p::ps => let next := chain ps; ⟨p.owned*next.owned,p.total*next.total⟩
def ordinaryDownward (first : Date) (limitedTo956c2 : Bool) :=
  first.year ≤ 2025 || limitedTo956c2
def ownership : Article "US:958" :=
  ⟨direct (fun q : Date × List Fraction × Bool => q.1.valid && q.1.year ≥ 2018 &&
         !q.2.1.isEmpty && q.2.1.all Fraction.valid)
      (fun (first,xs,exception) => (chain xs,ordinaryDownward first exception))⟩
def foreignControlled (first : Date) (usPerson alreadyOrdinaryCFC : Bool)
    (ownerAndCompanyUnderSpecialAttribution : Equity) :=
  first.year ≥ 2026 && usPerson && !alreadyOrdinaryCFC && controlled ownerAndCompanyUnderSpecialAttribution
def newControlled : Article "US:951B" :=
  ⟨direct (fun q : Date × Bool × Bool × Equity => q.1.valid)
    (fun (d,p,already,owner) => foreignControlled d p already owner)⟩
theorem future_distinct (d : Date) (isUS normal : Bool) (s : Equity)
   (newRule : foreignControlled d isUS normal s) :
    d.year > 2025 ∧ normal = false ∧ ordinaryDownward d false = false := by
  simp [foreignControlled] at newRule; simp [ordinaryDownward]; grind
def percentOwned (n : Nat) : Equity := ⟨⟨n,100⟩,⟨n,100⟩⟩
theorem ownership_edges :
    ownsTenth (percentOwned 10) ∧ !controlled (percentOwned 50) ∧
    insuranceAny (percentOwned 25) ∧ !specialPremiums (percentOwned 25) ⟨100,100⟩ ∧
    !specialPremiums (percentOwned 26) ⟨75,100⟩ ∧ specialPremiums (percentOwned 26) ⟨76,100⟩ :=
  by decide +kernel

-- §898. The old one-month-earlier election ends for an SFC's
-- year starting *after Nov 30*, before the §951B switch.
structure CorporateYear where
  first : Date
  cfcForSomePurpose : Bool
  sameShareholderMajorityEveryTestingDay : Bool
  majorityYearOrPrescribedEnd : Date
  validPriorOneMonthElectionEnd : Option Date
  specifiedOnNovember30FirstFollowingYear : Bool
def useYear (x : CorporateYear) :=
  if x.first.stamp ≤ 20251130 then
    (x.validPriorOneMonthElectionEnd.getD x.majorityYearOrPrescribedEnd,false)
  else (x.majorityYearOrPrescribedEnd,x.specifiedOnNovember30FirstFollowingYear)
def prescribedYear : Article "US:898" :=
  ⟨direct (fun v => v.cfcForSomePurpose && v.sameShareholderMajorityEveryTestingDay) useYear⟩
theorem year_sunset (x : CorporateYear) (h : x.first.stamp > 20251130) :
    (useYear x).1 = x.majorityYearOrPrescribedEnd := by
  simp [useYear,show ¬x.first.stamp ≤ 20251130 by omega]
end TaxLaw.Overseas
