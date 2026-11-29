import TaxLaw.AreaGrowth
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
structure Assignee where
  identity : String
  role : Actor
  adminWeight : Nat
  deriving FromJson, ToJson,Repr
structure District where
  comparison : Change
  agencyInOrder : List Position
  deriving FromJson,ToJson,Repr
structure StateShare where
  areas : List District
  rollRevenue : Receipts
  agencies : List Assignee
  actualCollections : Nat
  allowableAdminCost : Nat
  genericMethodAllOverridesResolved : Bool
  deriving FromJson,ToJson,Repr
structure Payment where
  identity : String
  entitlement : Nat
  beforeAdmin : Nat
  adminDebit : Nat
  cashToJurisdiction : Nat
  deriving ToJson,Repr,DecidableEq
structure Period where
  distributableLevy : Nat
  increments : List Int
  toCountyForAdmin : Nat
  agencies : List Payment
  deriving ToJson,Repr,DecidableEq
def validArea (n : Nat) (r : District) :=
  r.comparison.fiscal == 2025 && r.comparison.beforeAircraftIncluded ≤ r.comparison.beforeRoll &&
  r.comparison.currentAircraftIncluded ≤ r.comparison.currentRoll && r.agencyInOrder.length == n &&
  (r.agencyInOrder.map Position.adjustedGrowthPPM).sum == 1000000 &&
  r.agencyInOrder.all (fun p => p.supplementalPrior ≤ p.previousAllocation && carried p ≥ 0 &&
                               (p.mapFiled || p.adjustedGrowthPPM == 0))
def ratio (inc : Int) (r : District) := inc * movement r.comparison
def areaRows (inc d : Int) (r : District) : Except String (Int × List Nat) := do
  let n := ratio inc r
  if n%d != 0 then throw "Review fractional increments."
  let g := n/d
  let v ← r.agencyInOrder.mapM (fun p => do
    let amount := projected p g
    if amount < 0 || g*p.adjustedGrowthPPM % 1000000 != 0 then throw "Review rounding and negative balances."
    return amount.toNat)
  return (g,v)
def checks (q : StateShare) (r : Period) :=
  (r.agencies.map Payment.cashToJurisdiction).sum + r.toCountyForAdmin == q.actualCollections &&
  (r.agencies.map Payment.entitlement).sum == r.distributableLevy &&
  r.toCountyForAdmin ≤ q.allowableAdminCost
def dispatch (q : StateShare) : Except String Period := do
  let ids := q.agencies.map Assignee.identity
  let adminTotal := (q.agencies.map Assignee.adminWeight).sum
  let levy := pool q.rollRevenue
  let d := (q.areas.map (fun r => movement r.comparison)).sum
  if !q.genericMethodAllOverridesResolved || debt q.rollRevenue > q.rollRevenue.assessedLevy || levy == 0 ||
    adminTotal == 0 || d == 0 || ids.isEmpty || ids.eraseDups != ids || !q.areas.all (validArea ids.length) then
     throw "Need 2025 generic methodology, nonzero county totals, approved growth and administration weights and applicable maps."
  let inc := (levy : Int) - ((q.areas.flatMap District.agencyInOrder).map carried).sum
  let area ← q.areas.mapM (areaRows inc d)
  let weighted := (area.map Prod.snd).foldl (fun a b => List.zipWith Nat.add a b)
    (List.replicate ids.length 0)
  let result ← (List.zip q.agencies weighted).mapM (fun (r,a) => do
    let gross := q.actualCollections*a
    let transfer := reimbursed r.role (q.allowableAdminCost*r.adminWeight)
    if gross % levy != 0 || transfer % adminTotal != 0 || transfer/adminTotal > gross/levy then
       throw "Confirm exact unit allocations and prior year cost exclusions."
    return Payment.mk r.identity a (gross/levy) (transfer/adminTotal) (gross/levy-transfer/adminTotal))
  return ⟨levy,area.map Prod.fst,(result.map Payment.adminDebit).sum,result⟩
def collect (q : StateShare) : Except String Period :=
  match dispatch q with
  | .error m => .error m
  | .ok v => if checks q v then .ok v else .error "Unreconciled county collection"
theorem nothing_lost (q : StateShare) (v : Period) (h : collect q = .ok v) :
    (v.agencies.map Payment.cashToJurisdiction).sum + v.toCountyForAdmin = q.actualCollections ∧
    (v.agencies.map Payment.entitlement).sum = v.distributableLevy ∧
    v.toCountyForAdmin ≤ q.allowableAdminCost := by
  unfold collect at h
  split at h
  · contradiction
  split at h
  · cases h
    simp [checks] at *
    grind
  · contradiction
def towns (air : Nat) (shift : Bool) : StateShare :=
  let change : Int := if shift then 10000 else 0
  let front := [Position.mk 200000 0 change 500000 true,
     Position.mk 150000 0 (-change) 300000 true, Position.mk 150000 0 0 200000 true]
  let back := [Position.mk 200000 0 0 200000 true, Position.mk 100000 0 0 300000 true,
     Position.mk 200000 0 0 500000 true]
  let weight := if shift then 10 else 0
  ⟨[⟨⟨2025,50000000,0,65000000+air,air⟩,front⟩,⟨⟨2025,50000000,0,45000000,0⟩,back⟩],
     ⟨1160000,10000,0,70000⟩,
     [⟨"A",.county,465+weight⟩,⟨"B",.city,280-weight⟩,⟨"C",.school,355⟩],990000,11000,true⟩
end TaxLaw.Allot
