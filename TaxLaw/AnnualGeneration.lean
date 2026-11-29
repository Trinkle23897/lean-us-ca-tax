import TaxLaw.TankMaintenance
import TaxLaw.GraduatedDelinquency
namespace TaxLaw.Environmental
open SourceReading Procedure Merchants Lean
/-- Use complete taxable quantities by site. For mixed exempt sites the
    statutory threshold must be determined separately. -/
def tonsCharged (milliTons : Nat) :=
 if milliTons<5000 then 0 else (milliTons+999)/1000
theorem five_is_included (n : Nat) (h : n≥5000) :
 5≤tonsCharged n ∧ n≤1000*tonsCharged n ∧ 1000*tonsCharged n<n+1000 := by
 unfold tonsCharged; split <;> omega
def eligibleCount (groups : List (Nat × Nat)) :=
 (groups.map (fun (people,minutes) => if minutes>30000 then people else 0)).sum
theorem strict_hours (people : Nat) (groups : List (Nat × Nat)) :
 eligibleCount ((people,30000)::groups) = eligibleCount groups := by simp [eligibleCount]
def environmentalDollars (n : Nat) :=
 if n<100 then 0 else if n<250 then 1235 else if n<500 then 2651
 else if n<1000 then 15674 else 52997
structure Waste where
 calendar : Nat
 fullyChargeableBySiteMilliTons : List Nat
 dtscIndustryAndEmployerNotExempt : Bool
 groupCountAndMinutesEmployedHere : List (Nat × Nat)
 ordinarySubjectsCompleteSitesAndWorkersConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure Fees where
 chargedTonsPerSite : List Nat
 handlingFiscalStart : Nat
 handlingCents : Nat
 installmentCents : Nat
 prepaymentAndReturnNominalDates : Date × Date
 qualifyingPersons : Nat
 environmentalDollars : Nat
 environmentalReturnNominal : Date
 deriving Repr,DecidableEq,ToJson
def compute (w : Waste) : Except String Fees := do
 if w.calendar != 2025 || !w.ordinarySubjectsCompleteSitesAndWorkersConfirmed then
  throw "Requires confirmed 2025 ordinary generators with separately identified fully chargeable sites and verified employee minutes."
 let q := w.fullyChargeableBySiteMilliTons.map tonsCharged
 let persons := eligibleCount w.groupCountAndMinutesEmployedHere
 let fiscal := w.calendar+1
 return ⟨q,fiscal,6224*q.sum,3112*q.sum,ExciseAssessment.splitYear fiscal,persons,
   if w.dtscIndustryAndEmployerNotExempt then environmentalDollars persons else 0,
   monthEndAfter ⟨w.calendar,12,31⟩ 2⟩
def site (milliTons minutes : Nat) : Waste :=
 ⟨2025,[milliTons,4000],true,[(99,36000),(1,minutes)],true⟩
def dtsc (under : Nat) := !(under==43056 || under==43057)
def grandfather (event due : Date) (statute : Nat) :=
 if statute==1 then event.stamp≤20220630 && due.stamp≤20220930
 else if statute==2 then event.stamp≤20211231 && due.stamp≤20220228
 else statute==3 && event.stamp≤20220630 && due.stamp≤20221231
def name_43001 : Article "CA:43001" :=
  ⟨CivicProperty.institution "Hazardous Substances Tax Law."⟩
def external_43002 : Article "CA:43002" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (relevantHealthSafetyLawDefinition,internalExpressOverride) := q
    relevantHealthSafetyLawDefinition && !internalExpressOverride)⟩
def earliest_43002_3 : Article "CA:43002.3" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (reportEnds,completedApplicationReceived,generatedAndHandled,dtscDetermination) := q
    reportEnds.stamp>20220630 && dtscDetermination && generatedAndHandled.stamp/100≥completedApplicationReceived.stamp/100)⟩
def context_43003 : Article "CA:43003" :=
  ⟨ResourceFee.construction_46003.rule⟩
def continued_43005 : Article "CA:43005" :=
  ⟨ResourceFee.previous_46005.rule⟩
def entity_43006 : Article "CA:43006" :=
  ⟨ResourceFee.persons_46020.rule⟩
def authority_43007 : Article "CA:43007" :=
  ⟨ResourceFee.agency_46009.rule⟩
def tax_43008 : Article "CA:43008" :=
  ⟨onFacts (fun administeredAndCollectedHere : Bool => administeredAndCollectedHere)⟩
def tax_43008_1 : Article "CA:43008.1" :=
  ⟨tax_43008.rule⟩
def agency_43010 : Article "CA:43010" :=
  ⟨onFacts (fun feeSection : Nat => if dtsc feeSection then "Department of Toxic Substances Control" else "State Department of Health Services")⟩
def agency_43010_1 : Article "CA:43010.1" :=
  ⟨agency_43010.rule⟩
def director_43011 : Article "CA:43011" :=
  ⟨onFacts (fun feeSection : Nat => if dtsc feeSection then "Director of Toxic Substances Control" else "State Director of Health Services")⟩
def director_43011_1 : Article "CA:43011.1" :=
  ⟨director_43011.rule⟩
def payer_43012 : Article "CA:43012" :=
  ⟨onFacts (fun liableFeeOrTaxAdministeredHere : Bool => liableFeeOrTaxAdministeredHere)⟩
def payer_43013 : Article "CA:43013" :=
  ⟨payer_43012.rule⟩
def generator_43053 : Article "CA:43053" :=
  ⟨onFacts compute⟩
def register_43101 : Article "CA:43101" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (hsc25118,subject105190Or25205_2Or5Or6Or25) := q
    hsc25118 && subject105190Or25205_2Or5Or6Or25)⟩
def security_43102 : Article "CA:43102" :=
  ⟨ResourceFee.auction_50108_2.rule⟩
def prior_43507_5 : Article "CA:43507.5" :=
  ⟨onFacts (fun q : Date × Date × Nat =>
    let (date,due,paragraphNumber) := q
    grandfather date due paragraphNumber)⟩
end TaxLaw.Environmental
