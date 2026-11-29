import TaxLaw.Collectibles
namespace TaxLaw.PersonalLaw
open Lean
/-- Hypothetical sale immediately before transfer. §704(c),
    remedial allocations, tier ownership, restricted recognition,
    and mixed holding periods enter THROUGH the amounts allocated
    to the long-term interest under Treas. Reg. §1.1(h)-1(b). -/
structure Transfer where
  entity : Entity
  redemption : Bool
  longTermPortion : Bool
  recognizedBeforeOrdinary : Int
  ordinaryIncluding751 : Int
  shortCapital : Int
  allocatedCollectibles : Int
  allocated1250 : Nat
  deriving ToJson, FromJson, Repr

structure Separation where
  ordinary : Int
  short : Int
  long : Int
  collectibleGain : Nat
  gain1250 : Nat
  residualLong : Int
  notifyUnder751Rules : Bool
  deriving ToJson, DecidableEq, Repr

def enabled (x : Transfer) :=
  x.longTermPortion && !x.redemption &&
    (x.entity == .partnership || x.entity == .sCorp || x.entity == .nonGrantorTrust)

def splitInterest (x : Transfer) : Separation :=
  let long := x.recognizedBeforeOrdinary-x.ordinaryIncluding751-x.shortCapital
  let gold := if enabled x then x.allocatedCollectibles.toNat else 0
  let building := if enabled x && x.entity == .partnership then x.allocated1250 else 0
  ⟨x.ordinaryIncluding751,x.shortCapital,long,gold,building,long-gold-building,gold + building > 0⟩

theorem look_through (x : Transfer) :
    let r := splitInterest x
    Rules.Clauses (x.longTermPortion ∧
        (x.entity = .partnership ∨ x.entity = .sCorp ∨ x.entity = .nonGrantorTrust))
      x.redemption (0,0)
      (x.allocatedCollectibles.toNat, if x.entity = .partnership then x.allocated1250 else 0)
      (0,0) (r.collectibleGain,r.gain1250) := by
  simp only [Rules.Clauses,splitInterest, enabled]
  grind

theorem conserved (x : Transfer) :
    let r := splitInterest x
    r.ordinary + r.short + r.residualLong + r.collectibleGain + r.gain1250 =
      x.recognizedBeforeOrdinary ∧
    (r.notifyUnder751Rules = true ↔ r.collectibleGain ≠ 0 ∨ r.gain1250 ≠ 0) := by
  simp only [splitInterest,decide_eq_true_eq]; omega

-- Recreate the five published cases including assumed debt.
def equalPartner (special badValue : Bool) : Transfer :=
  let cash := if special then 16000 else 15000
  let debt := 2000 / 2
  let outside := 9000 + debt
  let asset := if badValue then (-2000:Int) else 2000
  ⟨.partnership,false,true,cash+debt-outside,14000/2,0,
    if special then asset else asset/2,0⟩

def antiques : Transfer := ⟨.sCorp,false,true,150-100,0,0,300/3,0⟩
def splitHolding : Transfer := ⟨.partnership,false,true,7000,2000,(7000-2000)/2,2000/2,0⟩

theorem treasury_five :
    splitInterest (equalPartner false false) = ⟨7000,0,-1000,1000,0,-2000,true⟩ ∧
    splitInterest (equalPartner true false) = ⟨7000,0,0,2000,0,-2000,true⟩ ∧
    splitInterest (equalPartner false true) = ⟨7000,0,-1000,0,0,-1000,false⟩ ∧
    splitInterest antiques = ⟨0,0,50,100,0,-50,true⟩ ∧
    splitInterest splitHolding = ⟨2000,2500,2500,1000,0,1500,true⟩ := by decide +kernel
end TaxLaw.PersonalLaw
