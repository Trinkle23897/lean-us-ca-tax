import TaxLaw.StreetSalesElection
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives
open California (Date)

/-- Self-certification at reservation is distinct from later disclosure.
    The sector tests refer to an already established manufacturer/producer. -/
inductive IndustryProof where
  | ordinary
  | semiconductor (chipsFundingOrCreditClaimedOrIntended : Bool)
  | electricAircraft (received6010_8 : Bool)
  | lithium (paysPart25 : Bool)
  | battery (manufacturingGross allGross : Nat)
  deriving Repr,ToJson,FromJson

def specialIndustry : IndustryProof → Bool
  | .ordinary => false
  | .semiconductor c | .electricAircraft c | .lithium c => c
  | .battery m g => g>0 && m≤g && g≤2*m

structure HiringDate where
  employeeYear : Nat
  newHire : Date
  report1088_5 : Date
  requested : Date
  annualStatement : Option Date
  industry : IndustryProof
  performedInDesignatedAreaOnHire : Bool
  providedVerificationOnRequest : Bool
  otherwiseQualifiedOriginalReturn : Bool
  deriving Repr,ToJson,FromJson

def industrialPeriod (x : HiringDate) :=
  x.employeeYear≥2023 && x.employeeYear<2026 && specialIndustry x.industry

def hiringDates (x : HiringDate) :=
  x.newHire.valid && x.report1088_5.valid && x.requested.valid && x.annualStatement.all (·.valid) &&
  x.employeeYear≥x.newHire.year && x.report1088_5.stamp≥x.newHire.stamp && x.requested.stamp≥x.newHire.stamp

/-- Calendar years and the ordinary (unextended) certification deadline. -/
def employeeDeadline (x : HiringDate) :=
  if specialIndustry x.industry && x.newHire.year==2023 then 20240131
  else (California.Statute.plusDays 30 x.report1088_5).stamp

def onTimeNEC (x : HiringDate) :=
  x.requested.stamp≤employeeDeadline x &&
   (x.newHire.year==x.employeeYear || x.annualStatement.any fun d =>
      d.year==x.employeeYear && d.stamp≤10000*x.employeeYear+315)

def area (x : HiringDate) :=
   x.performedInDesignatedAreaOnHire || industrialPeriod x

def candidateNEC (x : HiringDate) :=
   x.newHire.year≥2014 && x.newHire.year<2026 && x.employeeYear≤2029 &&
   x.employeeYear≤x.newHire.year+5 && area x && onTimeNEC x && x.otherwiseQualifiedOriginalReturn

/-- Only pay actually inside the sixty-month window is computed downstream. -/
def preflightNEC (x : HiringDate) : Option (Nat × Bool × Bool) :=
  if !hiringDates x then none
  else
    let missing := industrialPeriod x && !x.providedVerificationOnRequest
    some (employeeDeadline x,candidateNEC x && !missing,missing)

theorem grandfathered_or_industrial (x : HiringDate) (v : Nat × Bool × Bool) :
   preflightNEC x=some v ↔ hiringDates x ∧ v.1=employeeDeadline x ∧
    (v.2.2 ↔ industrialPeriod x ∧ ¬x.providedVerificationOnRequest) ∧
    (v.2.1 ↔ x.newHire.year≥2014 ∧ x.newHire.year≤2025 ∧
     x.employeeYear≤min 2029 (x.newHire.year+5) ∧
     (x.performedInDesignatedAreaOnHire ∨ industrialPeriod x) ∧ onTimeNEC x ∧
     x.otherwiseQualifiedOriginalReturn ∧ ¬v.2.2) := by
  obtain ⟨a,b,c⟩:=v
  simp [preflightNEC,candidateNEC,area];grind

theorem no_geographic_waiver_after_2025 (x : HiringDate) (h : x.employeeYear≥2026)
    (ok : preflightNEC x=some (d,true,m)) : x.performedInDesignatedAreaOnHire := by
  have := (grandfathered_or_industrial ..).mp ok
  simp [industrialPeriod] at this
  grind

def necDate (receipts : Nat) : HiringDate :=
  ⟨2025,⟨2023,10,22⟩,⟨2023,10,31⟩,⟨2024,1,31⟩,some ⟨2025,3,14⟩,
    .battery receipts 900000,false,true,true⟩

def startFTE (q : Nat × Bool × FT) : Option (Nat × Nat) :=
   if q.1<2014 then none else some (q.1-1,if q.2.1 then 0 else unitsFT q.2.2)

theorem annual_units (q : Nat × Bool × FT) (v : Nat × Nat) :
    startFTE q=some v ↔ 2014≤q.1 ∧
    v.1=(if q.1=2014 then 2013 else q.1-1) ∧
    v.2=(if q.2.1 then 0 else
      q.2.2.whole*26000 + 13*(q.2.2.hourly.map (min 2000)).sum +
         500*(q.2.2.salaried.map (min 52)).sum) := by
  cases v; simp [startFTE,unitsFT];grind
end TaxLaw.StateCreditLaw
