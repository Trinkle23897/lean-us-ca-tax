import TaxLaw.CombinedReporting

namespace TaxLaw.Multistate
open Lean SourceReading
open California.Enterprise (Factor)

inductive Territory where | state | dc | possession | foreign
  deriving Repr, BEq, ToJson, FromJson

def insideUS (t : Territory) := t == .state || t == .dc

structure EdgeGroup where
  electionYear : Nat
  activeUnder25113 : Bool
  taxpayerSubjectToPart11 : Bool
  filedDiscoveryConsent : Bool
  dividendAgreement : Bool
  deriving Repr, ToJson, FromJson

def qualifiedEdge (x : EdgeGroup) :=
  x.activeUnder25113 && x.taxpayerSubjectToPart11 && x.filedDiscoveryConsent && x.dividendAgreement

def significant (f : Factor) := validShare f && 100*f.here ≥ 15*f.total
def functional (votes : Factor) (sameLine : Bool) (inputsOutputsEitherSide : List Factor) :=
  (sameLine && validShare votes && 2*votes.here > votes.total) ||
  inputsOutputsEitherSide.any significant

def usAssignedSale (t : Territory) (jurisdiction interIncluded : Bool) :=
  insideUS t && jurisdiction && !interIncluded

def stateRules (measuredByNetIncome hasDefinitions : Bool) :=
  measuredByNetIncome && hasDefinitions

/-- US portions are assigned under §25110(b)(3). The dollar inputs
    represent one separately characterized item. Subpart F is adjusted
    under Reg. 25110(d). Do not add a second US inclusion automatically. -/
structure Member where
  groupFacts : EdgeGroup
  inWorldwide : Bool
  territory : Territory
  election931to934 : Bool
  discOrExportTrade : Bool
  bank : Bool
  usProperty : Factor
  usPayroll : Factor
  usSales : Factor
  worldwideItem : Int
  booksUSItem : Int
  cfc : Bool
  caSubpartF : Nat
  currentEP : Int
  usItemsOrFactors : Bool
  deriving Repr, ToJson, FromJson

def domestic (m : Member) :=
  m.discOrExportTrade || (insideUS m.territory && !m.election931to934)

def testFactor (m : Member) := weightedBy m.usProperty m.usPayroll m.usSales 1
def includeAll (m : Member) :=
  let f := testFactor m
  domestic m || (!m.bank && validShare f && 5*f.here ≥ f.total)

inductive Extent where | excluded | all | usBooks | subpart
  deriving Repr, ToJson, DecidableEq

structure Portion where
  scope : Extent
  numerator : Int
  denominator : Nat
  deriving Repr, ToJson, DecidableEq

def includedAmount (m : Member) : Except String Portion := do
  if !qualifiedEdge m.groupFacts || m.groupFacts.electionYear < 2006 || m.groupFacts.electionYear > 2025 then
    throw "Establish a qualifying election first"
  if !m.inWorldwide then return ⟨.excluded,0,1⟩
  if !domestic m && !m.bank &&
      !(validShare m.usProperty && validShare m.usPayroll && validShare m.usSales) then
    throw "Resolve absent or invalid US factors before applying the 20% test"
  if includeAll m then return ⟨.all,m.worldwideItem,1⟩
  if !m.cfc || m.caSubpartF = 0 then return ⟨.usBooks,m.booksUSItem,1⟩
  if m.currentEP ≤ 0 then throw "Verify current E&P and adjusted Subpart F"
  if m.usItemsOrFactors || m.booksUSItem != 0 || m.usProperty.here+m.usPayroll.here+m.usSales.here > 0 then
    throw "Coordinate overlapping Subpart F and US items and factors under §25110(a)(4)"
  let d := m.currentEP.toNat
  let n := min d m.caSubpartF
  let g := Nat.gcd n d
  return ⟨.subpart,m.worldwideItem * Int.ofNat (n/g),d/g⟩

def edge : Article "CA:25110" :=
  ⟨direct (fun m => (includedAmount m).toOption.isSome) (fun m => (includedAmount m).toOption)⟩

def edgeVersion : Article "CA:25116" :=
  ⟨direct (fun otherwiseApplies : Bool × Option Nat × Nat => !otherwiseApplies.1)
      (fun x => x.2.1.getD x.2.2)⟩

theorem bank_rule (m : Member) (bank : m.bank = true) : includeAll m = domestic m := by
  simp [includeAll,bank]

def abroad (p : Nat) (bank : Bool) : Member :=
  let z : Factor := ⟨p,10000⟩
  ⟨⟨2025,true,true,true,true⟩,true,.foreign,false,false,bank,z,z,z,100000,11000,false,0,0,true⟩

def controlledAbroad (n : Nat) : Member :=
  {abroad 0 false with cfc := true,booksUSItem := 0,caSubpartF := n,currentEP := 100000,usItemsOrFactors := false}

theorem fifth_test :
    (includedAmount (abroad 1999 false)).toOption = some ⟨.usBooks,11000,1⟩ ∧
    (includedAmount (abroad 2000 false)).toOption = some ⟨.all,100000,1⟩ ∧
    (includedAmount (abroad 2000 true)).toOption = some ⟨.usBooks,11000,1⟩ := by decide +kernel

theorem no_double :
    (includedAmount {controlledAbroad 33000 with booksUSItem := 1}).toOption = none ∧
    (includedAmount (controlledAbroad 150000)).toOption = some ⟨.subpart,100000,1⟩ := by decide +kernel

end TaxLaw.Multistate
