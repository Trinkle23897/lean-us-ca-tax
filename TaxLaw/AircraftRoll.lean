import TaxLaw.RateElections
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
structure Twelfths where
 city : Nat
 county : Nat
 elementary : Nat
 high : Nat
 deriving ToJson,Repr,DecidableEq
def schools (insideCity : Bool) (net : Nat) : Twelfths :=
 if insideCity then ⟨4*net,4*net,2*net,2*net⟩ else ⟨0,6*net,3*net,3*net⟩
theorem conserve (b : Bool) (n : Nat) :
 let s := schools b n
 s.city+s.county+s.elementary+s.high = 12*n ∧ s.elementary=s.high := by
 cases b <;> simp [schools] <;> omega
inductive Craft where
 | general | airTaxi | exclusiveCertifiedCarrier | emergencyDevice | listedOther
 deriving DecidableEq,Repr,FromJson,ToJson
inductive Ownership where
 | privateParty | publicCA | unitedStates | foreignGovernment | consulOrRepresentative
 deriving DecidableEq,Repr,FromJson,ToJson
structure Aircraft where
 flightDeviceFlown : Bool
 craft : Craft
 habitualCaCounty : Option String
 owner : Ownership
 inventory : Bool
 otherExemptionGranted : Bool
 methodAndValueApproved : Bool
 marketCents : Nat
 ratePpm : Nat
 requiredStatementMissed : Bool
 timelyWrittenAbatement : Bool
 reasonableNoWillfulFinding : Bool
 boardAbated : Bool
 cityWithTwoSchools : Option Bool
 deriving Repr,FromJson,ToJson
def qualifies (a : Aircraft) :=
 a.flightDeviceFlown && a.craft == .general && a.habitualCaCounty.isSome
def exempt (a : Aircraft) := a.owner != .privateParty || a.inventory || a.otherExemptionGranted
def abate (a : Aircraft) := a.timelyWrittenAbatement && a.reasonableNoWillfulFinding && a.boardAbated
def valuePenalty10 (a : Aircraft) :=
 if a.requiredStatementMissed && !abate a then a.marketCents else 0
structure AirRoll where
 penaltyTenthsCent : Nat
 taxCents : Nat
 sharesIfPaid : Option Twelfths
 deriving ToJson,Repr,DecidableEq
def planeBill (a : Aircraft) : AirRoll :=
 let pen := if exempt a then 0 else valuePenalty10 a
 let tax := if exempt a then 0 else ((10*a.marketCents+pen)*a.ratePpm)/10000000
 ⟨pen,tax,a.cityWithTwoSchools.map (schools · tax)⟩
def aircraftRoll (a : Aircraft) : Except String AirRoll :=
 if !qualifies a || !a.methodAndValueApproved || (a.boardAbated && !abate a) then
   .error "Verify general aircraft, situs, exemption, authorized value, rate and abatement."
 else .ok (planeBill a)
theorem no_tax_exempt (a : Aircraft) (h : exempt a=true) : (planeBill a).taxCents=0 := by
 simp [planeBill,h]
theorem abatement_removes_addition (a : Aircraft) (h : abate a=true) : valuePenalty10 a=0 := by
 simp [valuePenalty10,h]
def uniform : Article "CA:5301" :=
  ⟨CivicProperty.institution "Uniform countywide ad valorem taxation of covered aircraft in the state."⟩
def covered : Article "CA:5303" :=
  ⟨onFacts (fun q : Bool × Craft =>
    let (flown,craft) := q
    flown && craft==Craft.general)⟩
def exterior : Article "CA:5304" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (insideBoundary,cededUS) := q
    (insideBoundary,insideBoundary && cededUS))⟩
def usForeign : Article "CA:5331" :=
  ⟨onFacts (fun owner : Ownership => owner != Ownership.privateParty && owner != Ownership.publicCA)⟩
def publicState : Article "CA:5332" :=
  ⟨onFacts (fun owner : Ownership => owner == Ownership.publicCA)⟩
def atSitus : Article "CA:5362" :=
  ⟨onFacts (fun a : Aircraft => a.habitualCaCounty.map (fun c => (c,a.marketCents)))⟩
def guideValue : Article "CA:5363" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (prescribed,customInfluences) := q
    prescribed && !customInfluences)⟩
def reviewCommercial : Article "CA:5364" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (publicHearing,reviewed,approved) := q
    publicHearing && reviewed && approved)⟩
def ownerStatement : Article "CA:5365" :=
  ⟨onFacts (fun requested : Bool => if requested then some "Give valuation, identification and maintenance data to situs assessor." else none)⟩
def airportOwner : Article "CA:5366" :=
  ⟨onFacts (fun q : Date × Date =>
    let (lienDate,statisticalDeadline) := q
    (California.Statute.plusDays 15 lienDate,statisticalDeadline))⟩
def valuationPenalty : Article "CA:5367" :=
  ⟨onFacts valuePenalty10⟩
def movements : Article "CA:5368" :=
  ⟨onFacts (fun requested : Bool => if requested then some "Airport owners and operators report aircraft identity and arrival and departure data." else none)⟩
def personalRate : Article "CA:5391" :=
  ⟨onFacts (fun q : Nat × Aircraft =>
    let (year,a) := q
    if year≥1980 then some (aircraftRoll a) else none)⟩
def personalCollection : Article "CA:5392" :=
  ⟨CivicProperty.institution "Collect aircraft tax in the manner of personal property tax."⟩
def situsShares : Article "CA:5451" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (cityHere,hasSchools,amount) := q
    if hasSchools then some (schools cityHere amount) else none)⟩
def inside : Article "CA:5452" :=
  ⟨onFacts (schools true)⟩
def outside : Article "CA:5453" :=
  ⟨onFacts (schools false)⟩
def equalSchool : Article "CA:5454" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (both,pool) := q
    if both then some (pool,2) else none)⟩
def education : Article "CA:5455" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (elementary,high) := q
    elementary || high)⟩
def supplyDetails : Article "CA:5456" :=
  ⟨CivicProperty.institution "County auditor supplies distribution details fairly carrying out this chapter."⟩
def generalPlane (missed granted : Bool) : Aircraft :=
 ⟨true,.general,some "county",.privateParty,false,false,true,6000000,10000,missed,
   true,true,granted,some true⟩
end TaxLaw.SpecialAssets
