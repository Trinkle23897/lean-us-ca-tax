import TaxLaw.PlaneTax
namespace TaxLaw.AssetSitus
open SourceReading Procedure Merchants Lean
structure Contact where
 exchangedCrewPersonsOrFreight : Bool
 accidentalEmergency : Bool
 deriving Repr,ToJson,FromJson
def qualifies (x : Contact) := x.exchangedCrewPersonsOrFreight && !x.accidentalEmergency
structure Fleet where
 fractionalWithFAA : Bool
 leadAccepted : Bool
 caSitusContactsComplete : List Contact
 checkedPriorYearTypeLocalArrivals : Nat
 checkedPriorYearTypeLocalDepartures : Nat
 typeWorldwideMovements : Nat
 typeValueEstablished : Nat
 deriving Repr,ToJson,FromJson
structure Assessment where
 hasCaliforniaSitus : Bool
 onManager : Option Allocated
 deriving Repr,DecidableEq,ToJson
def fractional (x : Fleet) : Except String Assessment := do
 if !x.fractionalWithFAA || !x.leadAccepted then throw "需有 FAA 共有登记及接受指派的牵头县"
 let n := x.checkedPriorYearTypeLocalArrivals+x.checkedPriorYearTypeLocalDepartures
 if n > x.typeWorldwideMovements then throw "当地起降数不得超过全球"
 if !x.caSitusContactsComplete.any qualifies then return ⟨false,none⟩
 if x.typeWorldwideMovements == 0 then throw "首次运营等缺少全年分母的事项要复查"
 return ⟨true,some (portion x.typeValueEstablished n x.typeWorldwideMovements)⟩
theorem accidental_not_landing (c : Contact) (h : c.accidentalEmergency) :
 qualifies c = false := by simp [qualifies,h]
def managed (forced : Bool) : Fleet :=
 ⟨true,true,[⟨true,forced⟩],(if forced then 0 else 1),1,800,12000000⟩
def fractionalLanding : Article "CA:1160" :=
  ⟨onFacts qualifies⟩
def apportionFleet : Article "CA:1161" :=
  ⟨onFacts fractional⟩
def leadCounty : Article "CA:1162" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (dulyAccepted,individualCountyEnrolled,audit,years,counties) := q
    dulyAccepted && individualCountyEnrolled && (!audit || localAudit years counties))⟩
end TaxLaw.AssetSitus
