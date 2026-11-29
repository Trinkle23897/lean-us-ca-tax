import TaxCode.Individual.Form1040
import California.Credits

/-! Form 540, Schedule CA and Schedule P. Dollar arithmetic at worksheet
    lines. Inputs are for one 2025 return prepared under the same filing status
    federally and in California. A separately prepared AGI may also be used. -/
namespace California
open TaxCode.Individual Lean

structure Adjustments where
  treasuryInterest : Nat := 0
  otherStateMunicipalInterest : Nat := 0
  employerHSA : Nat := 0
  excluded1202Gain : Nat := 0
  otherAdditions : Nat := 0
  otherSubtractions : Nat := 0
  deriving FromJson, ToJson, Repr

/-- Avoid passing any below-AGI federal deductions, preferential gain rates or
    federal exemption amounts to California. Net gains are already in AGI. -/
-- RTC 17072 17083 17087 17133 17143 17201.6 17215.4 18152
def stateAGI (h : Household) (a : Adjustments) (federalAGI taxableSS : Int) :=
  federalAGI - taxableSS - h.unemployment - a.treasuryInterest - a.otherSubtractions +
    A.hsaDeduction h + A.educatorDeduction h + a.otherStateMunicipalInterest +
    a.employerHSA + a.excluded1202Gain + a.otherAdditions

theorem social_security_removed (h : Household) (a : Adjustments) (agi ss k : Int) :
    stateAGI h a (agi+k) (ss+k) = stateAGI h a agi ss := by
  unfold stateAGI; omega

def threshold : Filing → Int
  | .single | .mfs => 252203
  | .mfj | .qss => 504411
  | .hoh => 378310

-- RTC 17073 17073.5
def standard (h : Household) (spouseDependent : Bool) (additionalEarned : Nat) :=
  let full := if narrow h.filing then 5706 else 11412
  let earned := h.wages + h.seIncome - A.halfSeTax h + additionalEarned
  if h.canBeClaimedAsDependent || spouseDependent then min full (max 1350 (earned+450))
  else full

structure ItemInputs where
  propertyPaid : Nat
  mortgageDifference : Int := 0
  medicalDifference : Int := 0
  charityDifference : Int := 0
  miscSubjectToFloor : Nat := 0
  otherBeforeLimit : Nat := 0
  otherProtectedFederal : Nat := 0
  mortgageAMTAddback : Nat := 0
  investmentAMTDifference : Int := 0
  dependentExtraEarned : Nat := 0
  deriving FromJson, ToJson, Repr

structure Itemized where
  beforeLimit : Int
  reduction : Int
  forRegular : Int
  forAMT : Int
  deriving ToJson, Repr

-- RTC 17077
def limitation (f : Filing) (fedAGI total protectedAmount : Int) :=
  min (percent (pos (total-protectedAmount)) 80) (percent (pos (fedAGI-threshold f)) 6)

theorem no_limitation (f : Filing) {agi t p : Int} (ok : agi ≤ threshold f) :
    limitation f agi t p = 0 := by
  unfold limitation percent nearest pos; omega

/-- Ordinary contributions to public charities. Differences include the
    amounts already computed under any special basis, debt or carryover rules.
    Schedule P reverses the itemized limitation and removes AMT disallowances. -/
-- RTC 17062 17077 17201 17220 17225 17250.1
def itemized (h : Household) (a : ItemInputs) (fedAGI : Int) : Itemized :=
  let agi := pos fedAGI
  let medical := pos (h.medicalExpenses - portion agi 750)
  let misc := pos (Int.ofNat a.miscSubjectToFloor - percent agi 2)
  let donations := min (pos h.charitableCash) (percent agi 50)
  let total := (a.propertyPaid : Int) + pos (h.mortgageInterest + a.mortgageDifference) +
    pos (medical + a.medicalDifference) + pos (donations + a.charityDifference) +
    misc + a.otherBeforeLimit
  let reduced := limitation h.filing fedAGI total (medical + a.otherProtectedFederal)
  let disallowed := min medical (portion agi 250) + a.propertyPaid + a.mortgageAMTAddback +
    misc + a.investmentAMTDifference
  ⟨total, reduced, total-reduced, total-disallowed⟩

def personUnits (p : Person) (claimed : Bool) : Int :=
  if claimed then 0 else 1 + (if p.blind then 1 else 0) + (if p.age ≥ 65 then 1 else 0)

-- RTC 17054 17054.1
def exemption (h : Household) (spouseDependent : Bool) (fedAGI : Int) :=
  let units := personUnits h.head h.canBeClaimedAsDependent +
    (match h.spouse with
     | some p => personUnits p spouseDependent
     | none => if h.filing == .qss && !h.canBeClaimedAsDependent then 1 else 0)
  let step := if h.filing == .mfs then 1250 else 2500
  let loss := 6 * ((pos (fedAGI - threshold h.filing) + step - 1) / step)
  pos (153 - loss) * units + pos (475 - loss) * h.dependents.length

/-- AMT exclusion depends on aggregate gross receipts, not on net profit.
    If applicable, business adjustments are omitted and positive income removed. -/
structure BusinessAMT where
  grossReceipts : Nat
  taxableBusinessIncome : Int
  businessAdjustments : Int := 0
  deriving FromJson, ToJson, Repr

-- RTC 17062
def businessAMT (b : BusinessAMT) : Int :=
  if b.grossReceipts < 1000000 then -pos b.taxableBusinessIncome else b.businessAdjustments

/-- Exercise spread in whole dollars for rights that first became transferable
    or vested. Same-year dispositions require no separate exercise adjustment. -/
-- RTC 17062
def isoSpread (value cost : Nat) (disposedThisYear : Bool) : Nat :=
  if disposedThisYear then 0 else value - cost

structure Preferences where
  isoAdjustment : Nat := 0
  business : Option BusinessAMT := none
  otherAdjustments : Int := 0
  netNOLDifference : Int := 0
  limitedChildEarnings : Option Nat := none
  deriving FromJson, ToJson, Repr

def Preferences.net (p : Preferences) :=
  p.otherAdjustments + p.isoAdjustment + p.netNOLDifference +
    (p.business.map businessAMT).getD 0

def amtParams : Filing → Int × Int
  | .single | .hoh => (92749, 347808)
  | .mfj | .qss => (123667, 463745)
  | .mfs => (61830, 231868)

-- RTC 17062
def fullAMTI (f : Filing) (raw : Int) :=
  if f == .mfs then raw + min 61830 (percent (pos (raw - 479188)) 25) else raw

-- RTC 17062
def amtExemption (f : Filing) (amti : Int) (limitedEarnings : Option Nat) :=
  let (amount, start) := amtParams f
  let after := pos (amount - percent (pos (amti - start)) 25)
  match limitedEarnings with
  | some n => min after (9750 + (n : Int))
  | none => after

-- RTC 17062
def tentative (f : Filing) (amti : Int) (limitedEarnings : Option Nat) :=
  percent (pos (amti - amtExemption f amti limitedEarnings)) 7

def addAMT (regular tmt : Int) := pos (tmt - regular)

theorem higher_of_two (regular tmt : Int) :
    regular + addAMT regular tmt = max regular tmt := by
  unfold addAMT pos; omega

theorem exemption_exhausted (f : Filing) (amti : Int) (child : Option Nat)
    (over : amti ≥ (amtParams f).2 + 4 * (amtParams f).1) :
    amtExemption f amti child = 0 := by
  cases f <;> cases child <;> simp only [amtParams, amtExemption, pos, percent, nearest] at * <;>
    omega

end California
