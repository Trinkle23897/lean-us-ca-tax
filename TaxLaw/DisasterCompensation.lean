import TaxLaw.HomeConservation
import TaxLaw.Wildfire
namespace TaxLaw.ExclusionLaw
open Lean
open Disaster
deriving instance Repr,ToJson,FromJson for Payment,Assistance
deriving instance Repr,ToJson,DecidableEq for FederalRelief
-- The category specifies payer, use, and attribution to the
-- disaster. Mitigation covers the owner subject to the specified
-- enactment dates. It excludes disposition compensation.
def publicRelief (x : Assistance) (v : FederalRelief) : Prop :=
 let welfare := x.category=.governmentalGeneralWelfare
 let event := x.terrorMilitary692orFederal165 ∨ x.catastrophicCarrierOrOtherPerSecretary ∨
       (welfare ∧ x.applicableAuthorityWarrantsAssistance)
 let cost := x.paidToOrForIndividual ∧ event ∧ (welfare ∨
   x.category=.carrierDeathOrPersonalPhysicalInjury ∨
    (x.reasonableNecessaryAndAttributed ∧
     (x.category=.personalFamilyLivingFuneral ∨ x.category=.residenceOrContents)))
 let special := x.category=.mitigationStaffordOrNationalFloodAtEnactment ∧
     x.propertyOwnerHazardMitigationNotDisposition
 let n := v.barredWageCompensationSelfEmploymentBase
 (if special then n=x.amount else if cost then n=x.amount-x.expenseAlreadyCovered else n=0) ∧
 (if x.identifiedUnder139e then v.excluded=0 else
   if x.category=.air406 then v.excluded=x.amount else v.excluded=n) ∧
 v.prohibitedExpenditureDeductionOrCredit=min v.excluded n ∧
 v.prohibitedBasisIncrease=(if special then v.excluded else 0)
theorem incidence139 (x : Assistance) (v : FederalRelief) :
 some (relief x) = some v ↔ publicRelief x v := by
 cases v;cases h : x.category <;> simp [relief,h,generalPayment,isDisaster,publicRelief] <;> grind
def householdLoss : Assistance :=
 ⟨.residenceOrContents,true,23500,20100,true,false,false,true,false,false⟩

-- Effects of the two mutually exclusive authorities, each with
-- deduction, credit and basis restrictions. One calendar year.
structure AuthorizedAmount where
  source : Authority
  reliefAndAntiDuplication : Nat
  deriving Repr,ToJson,DecidableEq
def recorded (f : FirePayment) := f.declaration165iForestOrRangeFire.all
  (fun d => d.valid && d.year ≤ f.taxYear) &&
  f.otherwiseCompensatedPortion+f.lostWagesPaidByEmployerPortion≤f.gross
def wildfireExclusion (f : FirePayment) : Option AuthorizedAmount :=
  if recorded f then some ⟨instrument f,federalFire f⟩ else none
def DisasterYear (f : FirePayment) (a : AuthorizedAmount) : Prop :=
 recorded f ∧
 (a.source=.publicLaw118_148 ↔ 2020≤f.taxYear ∧ f.taxYear<2026) ∧
 (a.source=.code139M ↔ 2026≤f.taxYear) ∧
 (if f.paidToOrForIndividual ∧ f.compensatesResultingHarm ∧ f.taxYear≥2020 ∧
     f.declaration165iForestOrRangeFire.any (fun d => 20141231<d.stamp && (f.taxYear<2026 || d.stamp<20270101))
 then a.reliefAndAntiDuplication+f.otherwiseCompensatedPortion+f.lostWagesPaidByEmployerPortion=f.gross
 else a.reliefAndAntiDuplication=0)
theorem changing_authority (f : FirePayment) (v : AuthorizedAmount) :
 wildfireExclusion f = some v ↔ DisasterYear f v := by
 rcases v with ⟨s,n⟩;cases s <;> cases d : f.declaration165iForestOrRangeFire <;>
   simp [wildfireExclusion,DisasterYear,federalFire,instrument,d,recorded] <;> grind
-- The new section does not govern the earlier years. State
-- §17158.5 rules out only §3 of PL 118-148.
def from139M (x : FirePayment) :=
 if x.taxYear≥2026 then wildfireExclusion x else none
theorem effective139M (x : FirePayment) (v : AuthorizedAmount) :
 from139M x = some v ↔ DisasterYear x v ∧ v.source=.code139M := by
 unfold from139M
 have p := changing_authority x v
 unfold DisasterYear at p ⊢
 grind
def declined (p : FirePayment) := instrument p == .publicLaw118_148
theorem state_does_not_follow (p : FirePayment) (v : Bool) :
 some (declined p) = some v ↔ (v=true ↔ 2020≤p.taxYear ∧ p.taxYear≤2025) := by
 simp [declined,instrument];grind
def forestFire (yr : Nat) := {(wildfire true).wildfirePayment with taxYear:=yr}
end TaxLaw.ExclusionLaw
