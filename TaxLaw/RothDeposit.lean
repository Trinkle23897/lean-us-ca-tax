import TaxLaw.TransferWindow

namespace TaxLaw.Retirement
open Lean SourceReading TaxCode.Individual

-- IRS Pub. 590-A Worksheet 2-2. If filing separately and living
-- apart all year, both the starting point and width follow singles.
def threshold (f : Filing) (apart : Bool) : Nat × Nat :=
  if f == .mfj || f == .qss then (236000,10000)
  else if f == .mfs && !apart then (0,10000) else (150000,15000)
def reduced (limit width excess : Nat) :=
  if width ≤ excess then 0 else
    min limit (max 200 (10 * centsUp (limit * (width-excess)) (10*width)))

structure Deposit where
  filing : Filing
  separateApartAllYear : Bool
  age : Nat
  allowableCompensation : Nat
  magiRoth : Int
  traditional : Nat
  roth : Nat
  traditionalCarry : Nat
  rothCarry : Nat
  qualifyingTraditionalDistributions : Nat
  rothDistributions : Nat
  totalTraditionalValue : Nat
  totalRothValue : Nat
  afterCorrectiveDistributionsAndAllForm5329Adjustments : Bool
  deriving Repr, ToJson, FromJson

structure Carried where
  excessCurrent : Nat
  excessTotal : Nat
  chargeable : Nat
  federalExcise : Nat
  deriving Repr, DecidableEq, ToJson
def excessIRA (contributed allowed prior distributed freeAtBoth value : Nat) : Carried :=
  let current := contributed-allowed
  let carry := current+(prior-distributed-freeAtBoth)
  let base := min carry value
  ⟨current,carry,base,(6*base+50)/100⟩

structure AccountCaps where
  commonLimit : Nat
  rothLimit : Nat
  traditional : Carried
  roth : Carried
  totalFederal : Nat
  deriving Repr, DecidableEq, ToJson

def capPair (x : Deposit) : AccountCaps :=
  let both := min x.allowableCompensation (A.iraDollarLimit x.age).toNat
  let (floor,width) := threshold x.filing x.separateApartAllYear
  let roth := min (both-x.traditional) (reduced both width (x.magiRoth.toNat-floor))
  let t := excessIRA x.traditional both x.traditionalCarry x.qualifyingTraditionalDistributions
       (both-x.traditional-x.roth) x.totalTraditionalValue
  let r := excessIRA x.roth roth x.rothCarry x.rothDistributions (roth-x.roth) x.totalRothValue
  ⟨both,roth,t,r,t.federalExcise+r.federalExcise⟩

def depositOK (x : Deposit) :=
  x.afterCorrectiveDistributionsAndAllForm5329Adjustments &&
    (x.traditionalCarry == 0 || x.rothCarry == 0) &&
    (x.rothCarry == 0 || x.traditional == 0)
def contributionOverage : Article "US:4973" := ⟨direct depositOK capPair⟩
def deposits (x : Deposit) : Except String AccountCaps :=
  if depositOK x then .ok (capPair x)
  else .error "Use per-owner MAGI, 5329 values and prior carry after corrections. Mixed past excess, deductibility, earnings and special retirement accounts require further review."

theorem rollover_of_excess (p a prev w free v : Nat) :
    let t := excessIRA p a prev w free v
    t.chargeable ≤ v ∧ t.excessTotal+min prev (w+free) = t.excessCurrent+prev := by
  simp only [excessIRA]; omega

theorem shared_ira_limit (x : Deposit) :
    min x.traditional (capPair x).commonLimit + (capPair x).rothLimit ≤ (capPair x).commonLimit := by
  simp only [capPair]; omega

def rothExample (income : Nat) : Deposit :=
  ⟨.single,false,43,150000,income,0,7000,0,0,0,0,0,18000,true⟩
def overage : Deposit :=
  {rothExample 160000 with traditional := 8500, roth := 0,traditionalCarry := 2000,
                           qualifyingTraditionalDistributions := 500,totalTraditionalValue := 1200}

theorem illustrated_590a :
    (capPair (rothExample 150000)).rothLimit = 7000 ∧
    (capPair (rothExample 151000)).rothLimit = 6540 ∧
    (capPair (rothExample 164999)).rothLimit = 200 ∧
    (capPair (rothExample 165000)).rothLimit = 0 := by decide +kernel
end TaxLaw.Retirement
