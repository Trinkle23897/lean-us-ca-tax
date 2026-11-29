import TaxLaw.AssetElection
import California.Year

namespace TaxLaw.Machine
open SourceReading Lean California

inductive Choice where
  | ordinary | transition | electOut
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Qualified 2025 property acquired after 9/27/2017. Acquisition
    accounts for any earlier binding contract. Election made at the
    appropriate return/class level. -/
def bonusRate (stamp : Nat) (mode : Choice) (longPeriodOrAircraft : Bool) :=
  if mode == .electOut then 0
  else if stamp > 20250119 && mode != .transition then 100
  else if longPeriodOrAircraft then 60 else 40

theorem acquisition (stamp : Nat) (special : Bool) :
    bonusRate stamp .ordinary special = 100 ↔ stamp > 20250119 := by
  cases special <;> simp [bonusRate]

def midQuarter (total lastThree : Nat) := lastThree*5 > total*2
theorem forty (x : Nat) :
    ¬midQuarter (5*x) (2*x) ∧ midQuarter (5*x) (2*x+1) := by unfold midQuarter; omega

structure Production where
  integralPortionOfUSNonresidentialFactory : Nat
  producesQualifiedProductBySubstantialTransformation : Bool
  useIsTaxpayers : Bool
  requiredADS : Bool
  constructionBegan : Date
  originalUser : Bool
  purchased : Date
  armsLength179Purchase : Bool
  usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer : Bool
  serviceDate : Date
  designatedOnValidElection : Bool

def inWindow (d : Date) := d.valid && d.stamp > 20250119 && d.stamp < 20290101

def factory (x : Production) :=
  x.serviceDate.valid && x.serviceDate.stamp > 20250704 && x.serviceDate.stamp < 20310101 &&
  x.useIsTaxpayers && x.designatedOnValidElection && x.producesQualifiedProductBySubstantialTransformation &&
  !x.requiredADS &&
  ((x.originalUser && inWindow x.constructionBegan && x.constructionBegan.stamp ≤ x.serviceDate.stamp) ||
   (inWindow x.purchased && x.purchased.stamp ≤ x.serviceDate.stamp &&
    x.armsLength179Purchase && !x.usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer))

def qpp (x : Production) := if factory x then x.integralPortionOfUSNonresidentialFactory else 0

theorem no_early_qpp (x : Production) (h : x.serviceDate.stamp ≤ 20250704) : qpp x = 0 := by
  have bad : ¬x.serviceDate.stamp > 20250704 := by omega
  simp [qpp,factory,bad]

inductive Allowance where
  | qppBasis (x : Production)
  | qualifiedPersonalRate (acquisition : Date) (choice : Choice) (special : Bool)
  | midquarter (basisAfter179ExcludingInapplicable : Nat) (lastThree : Nat)

def accelerated : Article "US:168" := ⟨direct (fun t : Allowance => match t with
  | .qppBasis _ => true
  | .qualifiedPersonalRate d _ _ => d.valid && d.stamp > 20170927 && d.stamp ≤ 20251231
  | .midquarter n m => m ≤ n)
  (fun t => match t with
    | .qppBasis x => qpp x
    | .qualifiedPersonalRate d c s => bonusRate d.stamp c s
    | .midquarter n m => if m*5 > n*2 then 1 else 0)⟩

structure Car where
  truckOrVan : Bool
  bonus : Bool
  yearSinceService : Nat
  /-- 0-10000, here all income-producing use is qualified business use. -/
  useBP : Nat
  otherwiseAllowed : Nat
  deriving Repr, ToJson, FromJson

/-- Passenger auto placed in service 2025. Calendar years and steady
    qualified use. This sets a maximum, it does not compute basis. -/
def capAuto (state : Bool) (c : Car) :=
  let i := c.yearSinceService
  if state then
    if c.truckOrVan then if i==1 then 4360 else if i==2 then 6900 else if i==3 then 4150 else 2475
    else if i==1 then 3860 else if i==2 then 6100 else if i==3 then 3650 else 2175
  else if i==1 then if c.bonus && c.useBP > 5000 then 20200 else 12200
  else if i==2 then 19600 else if i==3 then 11800 else 7060

def limitedAuto (s : Bool) (x : Car) := min x.otherwiseAllowed ((capAuto s x*x.useBP+5000)/10000)

theorem personal_use (x : Car) (p : x.useBP ≤ 5000) (first : x.yearSinceService = 1) :
    limitedAuto false x ≤ 6100 := by
  have h : ¬x.useBP > 5000 := by omega
  simp only [limitedAuto,capAuto,first,h]
  simp; omega

def carRule (s : Bool) := direct (fun c => c.useBP ≤ 10000 && c.yearSinceService > 0)
  (fun c => (limitedAuto s c,decide (c.useBP ≤ 5000)))
def passenger : Article "US:280F" := ⟨carRule false⟩
def statePassenger : Article "CA:24349.1" := ⟨carRule true⟩

end TaxLaw.Machine
