import TaxLaw.CharityProperty

namespace TaxLaw.Charity
open Lean

structure Ledger where
  gifts : List Gift
  us : PropertySchedule
  ca : PropertySchedule
  priorFederal : List Vintage
  priorState : List Vintage
  /-- Balances checked for classification, NOL use, recomputation
      after a basis election, and earlier expiration or special law. -/
  valueEligibilityAndCarriesReviewed : Bool
  deriving Repr, ToJson, FromJson

structure ReturnYear where
  federal : Annual
  california : Annual
  rejectedFederal : List Nat
  rejectedState : List Nat
  deriving DecidableEq, Repr, ToJson

def clean (gs : List Gift) := gs.all valid && (gs.map Gift.key).eraseDups.length == gs.length

def ready (ca : Bool) (gs : List Gift) (e : PropertySchedule) (prior : List Vintage) :=
  validPrior ca prior && checkedGroup ca false false e gs &&
    (!e.reducesAllCapital ||
      (prior.all (fun v => v.balance.capital == 0) &&
       gs.all (fun g => major ca g.forUse g.group && match g.item with
        | .conservation .. => false
        | _ => true)))

-- Worksheet 2 itself is for current gifts. For prior public gifts
-- of competing types close to the overall limit, require allocation
-- review rather than inferring a priority across different vintages.
def clearPriority (base : Nat) (g : Groups) (old : List Vintage) :=
  let v := pool old
  let t := add g v
  let sums := t.cash+t.usual+t.capital
  let mixed := (v.cash > 0 && g.usual+g.capital > 0) || (v.usual > 0 && g.capital > 0) ||
    (v.usual+v.cash > 0 && v.capital > 0)
  let other := t.other+t.privateGain
  (!mixed || sums ≤ pct base 5) &&
   (v.capital == 0 || other == 0 || t.capital ≤ pct base 3)

def distribute (base : Nat) (x : Ledger) : ReturnYear :=
  ⟨settle base (groups false x.us x.gifts) x.priorFederal,
   settle base (groups true x.ca x.gifts) x.priorState,
   rejected false false x.gifts,rejected true false x.gifts⟩

def calculate (base : Nat) (x : Ledger) : Except String ReturnYear := do
  if !x.valueEligibilityAndCarriesReviewed || !clean x.gifts then
    throw "Review ownership, duplicates, timing, family stock usage, valuation and eligibility"
  if !ready false x.gifts x.us x.priorFederal || !ready true x.gifts x.ca x.priorState then
    throw "Review deduction election, carry revaluation, Form 8283 and similar-property appraisal"
  if !clearPriority base (groups false x.us x.gifts) x.priorFederal ||
      !clearPriority base (groups true x.ca x.gifts) x.priorState then
    throw "Review priority of competing carryovers and current gifts"
  return distribute base x

def receipt (ack : Bool) : Proofs :=
  ⟨true,true,true,true,some ⟨2026,1,9⟩,ack,⟨2026,4,10⟩,⟨2026,4,15⟩⟩

def sampleGift (id : Nat) (asset : Asset) : Gift :=
  ⟨id,⟨2025,10,23⟩,.charity true true true true true false true,
    .publiclySupported,false,false,false,asset,1,true,false,false,receipt true,receipt true,true⟩

def cited : PropertySchedule := ⟨true,false,false⟩
def donate (p : List Gift) : Ledger := ⟨p,cited,cited,[],[],true⟩

def fundGift (ack : Bool) :=
  {sampleGift 1 (.shares ⟨2016,4,14⟩ 60000 5500 5500 true 0 0) with
    donorFund := true, federal := receipt ack, california := receipt ack}

def fundCase (ack : Bool) := donate [fundGift ack]

def conservationCase :=
  donate [{sampleGift 1 (.conservation 96000 35000 35000 false) with
    qualifiedAppraisalObtainedAndReported := true}]

def cashCeiling := donate [sampleGift 1 (.cash 55000)]

def yearPriority (older : Nat) : Ledger :=
  let yr := [Vintage.mk older {capital := 20000},Vintage.mk 2023 {capital := 18000}]
  {donate [sampleGift 1 (.shares ⟨2016,4,14⟩ 25000 3000 3000 true 0 0)] with
    priorFederal := yr,priorState := yr}

set_option maxRecDepth 30000 in
theorem fund_difference :
    let q := fun t => (calculate 100000 (fundCase t)).toOption.map
      (fun r => (r.federal.beforeItemization,r.california.beforeItemization))
    q false = some (0,30000) ∧ q true = some (30000,30000) := by
  decide +kernel

theorem limits_2025 :
    let f := fun x => (calculate 100000 x).toOption.map
       (fun a => (a.federal.beforeItemization,a.california.beforeItemization))
    f cashCeiling = some (55000,50000) ∧ f conservationCase = some (50000,30000) := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem last_year_of_carry :
    ((calculate 100000 (yearPriority 2020)).toOption.map (fun x =>
      x.federal.ledger.map (fun r => (r.year,r.used.capital,r.expires.capital)))) =
    some [(2025,25000,0),(2020,5000,15000),(2023,0,0)] := by decide +kernel

end TaxLaw.Charity
