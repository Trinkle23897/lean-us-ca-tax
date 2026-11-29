import TaxLaw.SurvivingInterests
import TaxLaw.TransportProducts
namespace TaxLaw.JointCondition
open Lean
-- Use the lessee's classification and hours when leased. Receipts
-- and cost for the §6368.1(c) presumption belong to the lessor.
structure Marine where
  leasedOrForLease : Bool
  principalHireInterstateOrForeign : Bool
  interstate : Bool
  international : Bool
  operatorReceiptsCents : Nat
  ownerCostCents : Nat
  lessorReceiptsCents : Nat
  lessorCostCents : Nat
  hirePresumptionRebutted : Bool
  regularFishingPrincipalDeepSeaOutside : Bool
  fishingReceiptsCents : Nat
  fishingPresumptionRebutted : Bool
  hiredOffshoreFunctionalTime : Nat
  functionalTime : Nat
  deriving Repr,ToJson,FromJson
def presumedIrregular (receipts cost : Nat) :=
  receipts ≤ 2500000 && 10*receipts ≤ cost
theorem presumption_cutoff (r k : Nat) :
    presumedIrregular r k ↔ r ≤ min 2500000 (k/10) := by
  simp [presumedIrregular]; omega
def lowHire (m : Marine) :=
  if m.leasedOrForLease then presumedIrregular m.lessorReceiptsCents m.lessorCostCents
  else presumedIrregular m.operatorReceiptsCents m.ownerCostCents
def hire (literal : Bool) (m : Marine) :=
  let iso := if m.leasedOrForLease && literal then m.interstate && m.international
             else m.interstate || m.international
  iso && m.principalHireInterstateOrForeign && (!lowHire m || m.hirePresumptionRebutted)
def fishes (m : Marine) :=
  m.regularFishingPrincipalDeepSeaOutside && (m.fishingPresumptionRebutted || m.fishingReceiptsCents ≥ 2000000)
def offshore (m : Marine) :=
  m.functionalTime > 0 && m.hiredOffshoreFunctionalTime ≤ m.functionalTime &&
    5*m.hiredOffshoreFunctionalTime ≥ 4*m.functionalTime

def qualifies6368 (literal : Bool) (m : Marine) := hire literal m || fishes m || offshore m
theorem boat_owned (m : Marine) (no : m.leasedOrForLease = false) :
    (preview boatOwned [(1,hire true m),(2,fishes m),(3,offshore m)] = some .trueOnly ↔
     qualifies6368 true m) ∧ qualifies6368 false m = qualifies6368 true m := by
  constructor
  · apply_list boatOwned
    simp [qualifies6368]; grind
  · simp [qualifies6368,hire,no]
theorem boat_leased (m : Marine) (yes : m.leasedOrForLease) :
    (preview boatLeased [(1,hire true m),(2,fishes m),(3,offshore m)] = some .trueOnly ↔
     qualifies6368 true m) ∧
    lowHire m = presumedIrregular m.lessorReceiptsCents m.lessorCostCents := by
  constructor
  · apply_list boatLeased
    simp [qualifies6368]; grind
  · simp [lowHire,yes]
theorem regulation_difference (m : Marine) :
    qualifies6368 true m ≠ qualifies6368 false m ↔
    m.leasedOrForLease ∧ m.interstate ≠ m.international ∧ hire false m ∧
    (fishes m = false ∧ offshore m = false) := by
  simp only [qualifies6368,hire]
  grind
theorem can_rebut (m : Marine) :
    (m.fishingPresumptionRebutted → fishes m = m.regularFishingPrincipalDeepSeaOutside) ∧
    (m.hirePresumptionRebutted → hire false m =
       ((m.interstate || m.international) && m.principalHireInterstateOrForeign)) := by
  simp [hire,fishes]; grind
end TaxLaw.JointCondition
