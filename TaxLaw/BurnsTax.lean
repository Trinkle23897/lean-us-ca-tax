import TaxLaw.DealerAdvance
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
def qStart (d : Date) : Date := ⟨d.year,3*d.quarter-2,1⟩
def qNext (d : Date) := months (qStart d) 3
def qOnAfter (d : Date) := if d == qStart d then d else qNext d
def qIndex (d : Date) := 4*d.year+d.quarter-1
def burns : Article "CA:7200" := ⟨onFacts (fun _ : Unit => "Bradley-Burns Uniform Local Sales and Use Tax Law")⟩
def countyPower : Article "CA:7201" :=
  ⟨onFacts (fun boardActionConforms : Bool × Bool => boardActionConforms.1 && boardActionConforms.2)⟩
def noMandate : Article "CA:7207" :=
  ⟨onFacts (fun _ : Unit => ("No duty to adopt","No duty to increase rate"))⟩
def digitalLocal : Article "CA:7202.1" :=
  ⟨direct (fun retailDigital : Date × Bool => retailDigital.1.year ≥ 2027 && retailDigital.2)
    (fun _ => "Apply §6010.5(b) sourcing to Part 1.5")⟩
def byReference : Article "CA:7203.2" :=
  ⟨direct (fun partOrdinance : Bool => partOrdinance)
    (fun _ => "Required §§7202–7203 terms incorporated as amended irrespective of adoption date")⟩
def exchange (notice event : Date) :=
  event.valid && notice.valid && civilDay ⟨2004,7,1⟩ ≤ civilDay event &&
    civilDay event < civilDay (qNext (California.Statute.plusDays 90 notice))
def exchangeRules : Article "CA:7203.1" :=
  ⟨direct (fun x : Date × Date => exchange x.1 x.2)
    (fun _ => (10000,7500,"County and city ceiling in ppm. Automatic, no vote. Temporarily adjust prior sharing agreements."))⟩
structure Burns where
  validMatchingOrdinancesSitusAndBaseDetermined : Bool
  cityRatePPM : Nat
  afterOtherExemptionsCents : Nat
  useInsteadOfSale : Bool
  saleSubjectUnderThisPartAnywhereInState : Bool
  aircraftOperatorDirectExclusiveAuthorizedCommonCarrier : Bool
  salePrincipallyOutsideCity : Bool
  salePrincipallyOutsideCounty : Bool
  useUnderCertificateForHire : Bool
  fuelOrPetroleum : Bool
  deriving ToJson, Repr, FromJson
def coveredBurns (x : Burns) :=
  x.validMatchingOrdinancesSitusAndBaseDetermined && x.cityRatePPM ≤ 10000 &&
   (!x.salePrincipallyOutsideCounty || x.salePrincipallyOutsideCity)
def duplicateUse (x : Burns) := x.useInsteadOfSale && x.saleSubjectUnderThisPartAnywhereInState
def air (x : Burns) (outside : Bool) := x.aircraftOperatorDirectExclusiveAuthorizedCommonCarrier &&
  if x.useInsteadOfSale then x.useUnderCertificateForHire else outside
def reduced (x : Burns) := air x x.salePrincipallyOutsideCounty && !x.fuelOrPetroleum
def imposed (x : Burns) := if duplicateUse x then 0 else if reduced x then 2500 else 12500
def city (x : Burns) :=
  if duplicateUse x || air x x.salePrincipallyOutsideCity then 0 else x.cityRatePPM
def credit (x : Burns) := min (city x) (imposed x)
-- Exact amounts. Divisor in both county and city computations is 1,000,000.
structure Split where
  totalPPM : Nat
  countyNetPPM : Nat
  cityPPM : Nat
  totalMillionthCents : Nat
  deriving ToJson, Repr, DecidableEq
def part15 (x : Burns) : Split :=
  ⟨imposed x, imposed x - credit x, city x, x.afterOtherExemptionsCents * imposed x⟩
def countyRetail : Article "CA:7202" :=
  ⟨direct (fun x => coveredBurns x && !x.useInsteadOfSale) part15⟩
def countyUse : Article "CA:7203" :=
  ⟨asRule ⟨(fun x => coveredBurns x && x.useInsteadOfSale),duplicateUse,part15,fun _ => ⟨0,0,0,0⟩⟩⟩
theorem use_after_sale (x : Burns) (h : duplicateUse x) : part15 x = ⟨0,0,0,0⟩ := by
  simp [part15,imposed,city,credit,h]
theorem county_city (x : Burns) (h : coveredBurns x = true) :
    (part15 x).cityPPM + (part15 x).countyNetPPM = (part15 x).totalPPM := by
  have a : reduced x = true → air x x.salePrincipallyOutsideCity = true := by
    simp only [coveredBurns,reduced,air] at *; grind
  have b : city x ≤ imposed x := by simp only [city,imposed,coveredBurns] at *; grind
  simp only [part15,credit,Nat.min_eq_left b]; omega
def localBill (x : Burns) : Except String Split := do
  if !coveredBurns x then throw "Verify current city and county ordinances, taxable base, situs and exemptions."
  return part15 x
def transport (operator oil : Bool) : Burns :=
  ⟨true,10000,2000000,false,false,operator,true,true,true,oil⟩
def redevelopmentCredit : Article "CA:7202.5" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1)
    (fun optedInDueLocalDueAgency => min optedInDueLocalDueAgency.2.1 optedInDueLocalDueAgency.2.2)⟩
def securityOfBond : Article "CA:7202.8" :=
  ⟨direct (fun pledge33641AndBondsOutstanding : Bool × Bool => pledge33641AndBondsOutstanding.1)
    (fun x => ("Protected contract obligation",if x.2 then "No repeal of §7202.6 authority" else ""))⟩
end TaxLaw.Local
