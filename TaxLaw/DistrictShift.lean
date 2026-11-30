import TaxLaw.MultiCounty
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def residentShift (y county city : Nat) := direct (fun z : Nat × Nat × Nat => z.1 == y)
    (fun (_,countyPopulation,cityPopulation) => county*countyPopulation+city*cityPopulation)
def earlyShift : Article "CA:97" := ⟨residentShift 1992 192 165⟩
def nextShift : Article "CA:97.1" := ⟨residentShift 1993 78 99⟩
structure LocalDistrict where
  district2AlamedaContraCosta : Bool
  multicounty1992 : Bool
  multicountyJuly1979 : Bool
  hospital : Bool
  cityCouncilBoard : Bool
  wholesaleWater : Bool
  countywide : Bool
  primarilyFloodControl : Bool
  fire : Bool
  transit : Bool
  police20000 : Bool
  memorial1170 : Bool
  communityDistrict : Bool
  successorPoliceSameAreaSupervisorsRequested : Bool
  deriving Repr,ToJson,FromJson
structure Shift where
  district : LocalDistrict
  annual1991 : Nat
  -- For countywide nonretail water agencies enter the general fund's
  -- property-tax receipts. Other districts enter eligible report revenue.
  controllerRevenuesOtherwise : Nat
  included50075_53311_53970 : Nat
  deemedPrior : Nat
  qualifyingPledge1991 : Nat
  safetyInReport : Nat
  certified13950 : Nat
  grossReductionAfterBaseExclusions1993 : Nat
  matchedDefinitionsAndBases : Bool
  deriving Repr,ToJson,FromJson
def multi92 (s : LocalDistrict) := s.multicounty1992 || s.district2AlamedaContraCosta
def fireSpecial (q : Shift) := if q.district.fire && q.annual1991 < 2000000 then q.included50075_53311_53970 else 0
def shiftable92 (d : LocalDistrict) := !multi92 d && !d.hospital && !d.cityCouncilBoard
def shiftable93 (d : LocalDistrict) := !d.memorial1170 && !d.hospital && !d.transit && !d.police20000 &&
  !d.multicountyJuly1979 && (!d.wholesaleWater || d.primarilyFloodControl)
def offset93 (q : Shift) := if q.district.communityDistrict then min 90000 q.safetyInReport else 0
def shift92 (x : Shift) :=
  let initial := 35*(x.deemedPrior-x.qualifyingPledge1991)
  if !shiftable92 x.district then 0
  else if x.district.wholesaleWater && x.district.countywide then
    min initial (10*x.controllerRevenuesOtherwise)
  else min initial (10*(x.controllerRevenuesOtherwise-fireSpecial x))
def shift93 (x : Shift) :=
  let credit := if x.district.communityDistrict && x.district.successorPoliceSameAreaSupervisorsRequested then 104000 else 0
  if shiftable93 x.district then x.grossReductionAfterBaseExclusions1993 - credit else 0
def simple92 : Article "CA:97.2" := ⟨onFacts shift92⟩
def smallFire : Article "CA:97.21" := ⟨onFacts fireSpecial⟩
def transit2 : Article "CA:97.22" := ⟨onFacts multi92⟩
def beforeFireIncrease : Article "CA:97.3" := ⟨onFacts shift93⟩
def memorial : Article "CA:97.32" :=
   ⟨direct LocalDistrict.memorial1170 (fun _ => "Not a district for this shift")⟩
def policeOffset : Article "CA:97.35" := ⟨onFacts offset93⟩
def compliance : Article "CA:97.34" :=
   ⟨direct (fun y : Nat × Nat × Shift => y.1 ≥ 1993)
    (fun (fy,restored1992,q) => (if fy == 1993 then restored1992 else 0,q.certified13950,
      "Add restoration then exclude established water compliance costs for covered shift. May charge pro rata actual reasonable costs."))⟩
theorem memorial_protected (s : Shift) (h : s.district.memorial1170) : shift93 s = 0 := by
  simp [shift93,shiftable93,h]
theorem special_size (s : Shift) (h : s.annual1991 ≥ 2000000) : fireSpecial s = 0 := by
  simp [fireSpecial,Nat.not_lt.mpr h]
structure Educational where
  specialFireExclusion : Nat
  initialShift1992Cents : Nat
  policeBaseExclusion1993 : Nat
  waterBaseExclusion1993 : Nat
  separateReduction1993 : Nat
  deriving Repr,ToJson,DecidableEq
def earmark (s : Shift) : Except String Educational := do
  if !s.matchedDefinitionsAndBases || s.qualifyingPledge1991 > s.deemedPrior ||
    fireSpecial s > s.controllerRevenuesOtherwise then
    throw "Check fiscal year, 1989 Controller or permitted fallback, §97.3 amount, special revenue and debts."
  return ⟨fireSpecial s,shift92 s,offset93 s,s.certified13950,shift93 s⟩
def small (amount : Nat) : Shift :=
  ⟨⟨false,false,false,false,false,false,false,false,true,false,false,false,false,false⟩,
    amount,1400000,500000,530000,30000,0,0,25000,true⟩
end TaxLaw.Allot
