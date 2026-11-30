import TaxLaw.TemporaryMunicipalContributions
import TaxLaw.EducationRevenueRecipients

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive EmergencyDistrictKind where
  | ordinary | transit | laguna | shadeTreeFire | statutoryPolice | fire1988 | freeLibrary
  | schoolLibrary | library19400 | townLibrary | otherLibrary | memorial | vector
  | designatedPest | health | water13950
  deriving Repr, ToJson, FromJson, DecidableEq

structure SpecialContribution where
  id : Nat
  enterpriseFunctions : Bool
  kind : EmergencyDistrictKind
  dissolvedBeforeJuly2006 : Bool
  propertyTax2001 : Nat
  coveredPoliceOrFireRevenue : Nat
  netPublicSafety5500 : Option Nat
  otherNonenterpriseRevenue : Nat
  allRevenues2001 : Nat
  payableThisYear : Nat
  soleSourceFixedAssetDebt : Nat
  currentCountyAllocation : Nat
  otherCountiesAllocation : Nat
  controllerSupplementalWeight : Nat
  priorCutWhenHealthReliefAffects : Option Nat
  deriving Repr, ToJson, FromJson

def enterpriseCutApplies (q : SpecialContribution) :=
  q.enterpriseFunctions && ![.shadeTreeFire,.health,.water13950].contains q.kind

def libraryKinds : List EmergencyDistrictKind :=
  [.freeLibrary,.schoolLibrary,.library19400,.townLibrary,.otherLibrary]

def communityCutApplies (y : Nat) (q : SpecialContribution) :=
  (!q.enterpriseFunctions || q.kind == .water13950) &&
  ![.shadeTreeFire,.statutoryPolice,.fire1988,.memorial,.vector,.designatedPest].contains q.kind &&
  !libraryKinds.contains q.kind && !(q.kind == .health && y == 2005)

def subjectSpecialContribution (q : SpecialContribution) :=
  q.propertyTax2001 - (if enterpriseCutApplies q then q.coveredPoliceOrFireRevenue else
    q.netPublicSafety5500.getD q.coveredPoliceOrFireRevenue)

def legalDistrictCeiling (y : Nat) (q : SpecialContribution) :=
  let free := 100*(q.payableThisYear-q.soleSourceFixedAssetDebt)
  if y == 2005 then min free (q.priorCutWhenHealthReliefAffects.getD free) else free

def specialTaxCeiling (y : Nat) (q : SpecialContribution) :=
  min (legalDistrictCeiling y q) (10*q.allRevenues2001)

def lagunaExtension (y : Nat) (q : SpecialContribution) :=
  q.kind == .laguna && !q.dissolvedBeforeJuly2006 && (y == 2006 || y == 2007)

def initialDistrictCut (y : Nat) (q : SpecialContribution) :=
  let eligible := subjectSpecialContribution q
  let other := min eligible q.otherNonenterpriseRevenue
  let ceiling := legalDistrictCeiling y q
  if Allot.temporary y && enterpriseCutApplies q then
    if q.kind == .transit then min ceiling (3*eligible)
    else min (specialTaxCeiling y q) (40*(eligible-other)+10*other)
  else if communityCutApplies y q then
    let rate := if Allot.temporary y then (if q.kind == .laguna then 4 else 10)
      else if lagunaExtension y q then 6 else 0
    min ceiling (rate*eligible)
  else 0

def additionalCapacity (y : Nat) (q : SpecialContribution) :=
  if enterpriseCutApplies q && q.kind != .transit then
    specialTaxCeiling y q - initialDistrictCut y q else 0

structure DistrictContributionPeriod where
  year : Nat
  selected : SpecialContribution
  otherDistrictsWithRoom : List SpecialContribution
  reductionsElsewhereCents : Nat
  deriving Repr, ToJson, FromJson

-- All proportional redistributions use the same saturation procedure as
-- ERAF. Room and initial reductions are cents. Weights come from Controller.
def totalEnterpriseShare (x : DistrictContributionPeriod) : Option (Nat × Nat) := do
  let s := x.selected
  let y := x.year
  guard (Allot.temporary y && enterpriseCutApplies s)
  let base := initialDistrictCut y s
  let xs := s :: x.otherDistrictsWithRoom
  let need := 35000000000 - ((xs.map (initialDistrictCut y)).sum + x.reductionsElsewhereCents)
  if additionalCapacity y s == 0 || need == 0 then return (base,100)
  let active := xs.filter (fun z => additionalCapacity y z > 0)
  let ids := active.map (·.id)
  let rows := active.map fun z => WeightedRoom.mk z.id z.controllerSupplementalWeight (additionalCapacity y z)
  guard (ids.eraseDups == ids && rows.all (fun r => r.weight > 0) && (rows.map (·.room)).sum >= need)
  let (n,d) ← allocateUntilExcess rows.length rows s.id need 1
  return (base*d+n,100*d)

def insideOneCounty (x : SpecialContribution) (n d : Nat) :=
  if x.otherCountiesAllocation == 0 then (n,d)
  else (n*x.currentCountyAllocation,d*(x.currentCountyAllocation+x.otherCountiesAllocation))

def urgentEnterpriseAllocation (q : DistrictContributionPeriod) : List Finding :=
  let s := q.selected
  let year := q.year
  let active := Allot.temporary year && enterpriseCutApplies s
  let base := subjectSpecialContribution s
  let part := min base s.otherNonenterpriseRevenue
  let service := active && s.kind != .transit
  let share := totalEnterpriseShare q
  let p := share.getD (0,1)
  let fraction := insideOneCounty s p.1 p.2
  [instructionIf active "Temporary enterprise special district reduction.",
   centsIf (service && part == 0) (initialDistrictCut year s),
   centsIf (service && part == 0) (40*base),
   centsIf service (10*s.allRevenues2001),
   centsIf (active && !service) (initialDistrictCut year s) ++ instructionIf (active && !service) "Transit uses three percent.",
   centsIf (service && part > 0) (initialDistrictCut year s),
   centsIf (service && part > 0) (40*(base-part)),
   centsIf (service && part > 0) (10*part),
   shareIf share.isSome fraction.1 fraction.2,
   shareIf share.isSome p.1 p.2 ++ reviewIf (active && share.isNone) "Verify full statewide shortage, nontransit weights and unused ten-percent room." ++ dateIf active ⟨2004,10,25⟩ ++ dateIf active ⟨2004,11,12⟩ ++ instructionIf active "Controller reports combined reductions to Finance. Finance informs auditors. Reapportion repeatedly until target met.",
   shareIf share.isSome fraction.1 fraction.2 ++ instructionIf active "County deposits under section 97.3(d).",
   instructionIf active "Apply district definitions.",
   instructionIf (enterpriseCutApplies s) "Reported enterprise function outside Shade Tree fire, local health and qualified water exclusions.",
   amountIf active s.coveredPoliceOrFireRevenue ++ instructionIf active "Remove certified police and fire nonenterprise receipts.",
   amountIf active s.soleSourceFixedAssetDebt ++ instructionIf active "Protect sole-source 2002–03 debt service for land, structures, equipment or improvements.",
   instructionIf active "Controller uses latest available data when 2001 annual report lacks district data.",
   instructionIf (year >= 2005) "Exclude prior adjustment from recurring section 96.1 base."]

def urgentCommunityAllocation (q : DistrictContributionPeriod) : List Finding :=
  let s := q.selected
  let y := q.year
  let active := communityCutApplies y s && (Allot.temporary y || lagunaExtension y s)
  let special := s.kind == .laguna
  let exempt := fun (k : EmergencyDistrictKind) => amountIf (s.kind == k) 0
  let n := initialDistrictCut y s
  let localShare := insideOneCounty s n 100
  [instructionIf (Allot.temporary y) "Temporary nonenterprise special district reduction.",
   centsIf (active && !special) n,
   centsIf (active && special && Allot.temporary y) n ++ instructionIf (active && special && Allot.temporary y) "Orange County Laguna Niguel pays four percent.",
   centsIf (active && lagunaExtension y s) n ++ instructionIf (active && lagunaExtension y s) "Six percent applies for both subsequent years if not dissolved before July 2006.",
   shareIf active localShare.1 localShare.2,
   dateIf (Allot.temporary y) ⟨2004,10,25⟩ ++ instructionIf active "Controller informs Finance of each district and county reduction.",
   shareIf active localShare.1 localShare.2 ++ instructionIf active "Deposit to ERAF under section 97.3(d).",
   instructionIf active "Apply nonenterprise definitions.",
   instructionIf (communityCutApplies y s) "Solely nonenterprise district or qualified section 97.34 water agency.",
   instructionIf (!communityCutApplies y s) "Exclude from this reduction.",
   exempt .shadeTreeFire,
   exempt .statutoryPolice,
   exempt .fire1988,
   amountIf (libraryKinds.contains s.kind) 0,
   exempt .freeLibrary,
   exempt .schoolLibrary,
   exempt .library19400,
   exempt .townLibrary,
   exempt .memorial,
   exempt .vector,
   exempt .designatedPest,
   amountIf (s.kind == .health && y == 2005) 0,
   centsIf (y == 2005 && s.priorCutWhenHealthReliefAffects.isSome) (s.priorCutWhenHealthReliefAffects.getD 0) ++ instructionIf (y == 2005) "Health exclusion must not increase a district's total above its 2004–05 cut.",
   amountIf (active && s.netPublicSafety5500.isNone) s.coveredPoliceOrFireRevenue,
   optionalAmount (if active then s.netPublicSafety5500 else none) ++ instructionIf (active && s.netPublicSafety5500.isSome) "Use section 5500 district net safety expenditures.",
   amountIf active s.soleSourceFixedAssetDebt ++ instructionIf active "Reserve sole-source 2002–03 fixed asset debt service.",
   instructionIf active "Use latest available data if 2001 annual report lacks district figures.",
   instructionIf (y >= 2005) "Exclude prior shift from section 96.1 adjustments."]

def fullDistrictBudget : DistrictContributionPeriod :=
  let s : SpecialContribution := ⟨1,true,.ordinary,false,100000,0,none,0,500000,
      80000,0,50000,30000,8,none⟩
  let next := {s with id := 2, allRevenues2001 := 700000, controllerSupplementalWeight := 2}
  ⟨2004,next,[s],34989500000⟩

theorem unused_enterprise_caps_pass_to_other_districts :
    (totalEnterpriseShare fullDistrictBudget).map (fun (n,d) => n/d) = some 55000 := by decide +kernel

def lagunaSubsidy (year : Nat) (dissolved : Bool) : DistrictContributionPeriod :=
  let s := fullDistrictBudget.selected
  ⟨year,{s with enterpriseFunctions := false, kind := .laguna, dissolvedBeforeJuly2006 := dissolved},[],0⟩

theorem laguna_has_two_extra_years_only_if_intact :
    initialDistrictCut 2005 (lagunaSubsidy 2005 false).selected = 400000 ∧
    initialDistrictCut 2007 (lagunaSubsidy 2007 false).selected = 600000 ∧
    initialDistrictCut 2007 (lagunaSubsidy 2007 true).selected = 0 ∧
    initialDistrictCut 2008 (lagunaSubsidy 2008 false).selected = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
