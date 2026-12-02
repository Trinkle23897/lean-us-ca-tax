import TaxLaw.CheckFederalCostBasis

namespace TaxLaw.IndependentBasis
open StatutoryCheck
open CheckFederalEnergyCosts (cash cents)

open CheckFederalAssetCost in
def initial : Facts → Outcome Report
  | .purchase price payments =>
    let cost := (payments.map reallocated).sum + cents (consideration price)
    if payments.all good && 0 ≤ cost then .ordinary (.purchase (cash cost)) else .needs property
  | .substitute source (some paid) => .special (.substitution source paid)
  | .substitute _ none => .needs exception
  | .investmentUnit cost values =>
    if values.sum = 0 then .needs value
    else .special (.components (values.map fun x =>
      cash (cents x * cents (consideration cost) / cents values.sum)))
  | .differentDigitalAssetsExchanged fair fee => .special (.digital fair fee)

open CheckFederalAssetCost in
theorem initial_cost (q : Facts) : run q = initial q := by
  cases q with
  | purchase c ps =>
    by_cases g : ps.all good = true
    · simp [run,initial,price_and_taxes c ps g,basis]
    · simp [run,initial,g]
  | substitute kind amt => cases amt <;> rfl
  | investmentUnit price vs =>
    have h : allocation (consideration price) vs.sum = fun x =>
        cash (cents x * cents (consideration price) / cents vs.sum) := by
      funext x
      simp [allocation,Rat.mul_comm]
    simp [run,initial,h]
  | differentDigitalAssetsExchanged _ _ => rfl

open CheckFederalStockBasis CheckFederalSecurityAccounts CheckFederalSpecificLots

def prorated (sold size cost : Nat) := cents sold * cents cost / cents size

def portion (q : Disposal) : Outcome Calculation :=
  match locate q.inventory q.poolMemberLot with
  | none => .needs missing
  | some a =>
    let shares := q.inventory.filter (sharesAccount q.security a)
    let ordered := ReviewFederal.mergeByKey (fun l => l.acquired.stamp)
      (ReviewFederal.mergeByKey Lot.timeOrderWithinDay shares)
    let specific := requested q a
    bill prorated q a ordered (specific.getD (cut ordered 0 q.unitsRemoved)) specific.isSome

theorem share_price : applied = prorated := by
  funext n size cost
  unfold applied prorated
  grind

theorem designated_or_first (q : Disposal) : CheckFederalStockBasis.run q = portion q := by
  have same (ls : List Lot) (n : Nat) : fifo ls n = cut ls 0 n := by
    simpa using consumes_earliest ls n 0
  cases e : locate q.inventory q.poolMemberLot <;>
    simp [CheckFederalStockBasis.run,portion,e,inventory,ReviewFederal.sorted_by_key_eq,tickets,share_price,same]

open CheckFederalCostBasis

def lastDay (q : Change) :=
  let anniversary := q.started.stamp + 10000
  let expiry := max anniversary ((q.custodianExtendedThrough.map California.Date.stamp).getD 0)
  (q.firstDisposition.map (fun d => min d.stamp expiry)).getD expiry

def predict : CheckFederalCostBasis.Facts → Outcome Result
  | .cost x => attach .initial (initial x)
  | .identify x => attach .portions (portion x)
  | .leaveAverage q =>
    if !changes q then .outside
    else if !supported q then .needs dates
    else if q.seeksRevocation && q.priorMethod == .taxpayerWrittenSelection &&
        q.voluntaryWrittenNotice.any (fun d => d.stamp ≤ lastDay q) then
      .special (.originalRestoredSingleAccountVoid q.beforeAveraging)
    else .ordinary (.prospectiveOnly q.basisImmediatelyBeforeChange)

theorem all_facts (q : CheckFederalCostBasis.Facts) :
    CheckFederalCostBasis.basis.run q = predict q := by
  change CheckFederalCostBasis.run q = _
  cases q with
  | cost _ => simp [CheckFederalCostBasis.run,predict,initial_cost]
  | identify _ => simp [CheckFederalCostBasis.run,predict,designated_or_first]
  | leaveAverage r =>
    have h : revoked r = (r.seeksRevocation && r.priorMethod == .taxpayerWrittenSelection &&
        r.voluntaryWrittenNotice.any (fun d => d.stamp ≤ lastDay r)) := by
      cases a : r.voluntaryWrittenNotice <;> cases b : r.firstDisposition <;>
        simp [revoked,lastDay,a,b] <;> grind
    simp [CheckFederalCostBasis.run,predict,h]

theorem seller_tax :
    CheckFederalCostBasis.run (.cost (.purchase ⟨10000000,0,[],0⟩
      [⟨⟨⟨2025,1,1⟩,⟨2025,4,30⟩,⟨2025,3,26⟩,100000,false,.seller,false,false,0⟩,100000⟩])) =
        .ordinary (.initial (.purchase ⟨10070000,1⟩)) := by decide +kernel

-- Both lots belong to one owner, security and custodial account.
def older (year : Nat) (entered : Nat) (coveredLot : Bool) : Lot :=
  {oldest with
    acquired := ⟨year,1,4⟩, singleAccount := none
    currentPlan := some {drip with dateAcquiredOrEnteredPlan := ⟨entered,2,1⟩}
    coveredUnder6045gAndRegulations := coveredLot
    election := if coveredLot then .taxpayerWrittenSelection else .noncoveredReturnElection true}

def younger (year : Nat) (coveredLot : Bool) : Lot :=
  {older year year coveredLot with
    id := 2, acquired := ⟨year,2,1⟩, basisBeforeSale := ⟨30000,30000⟩}

def stocks (a b : Lot) : Disposal :=
  {sample with inventory := [a,b], unitsRemoved := 5, event := .saleOrExchange 15000}

def saleBasis (r : Outcome Calculation) : Option (Int × Int) :=
  match r with
  | .ordinary c => do
    let line ← c.usedOrTransferred.head?
    let pnl ← line.realizedGainOrLoss
    pure (line.gainBasis.centsNumerator,pnl.centsNumerator)
  | _ => none

theorem transfer_charge :
    let q := stocks (older 2013 2013 true) (younger 2014 true)
    CheckFederalStockBasis.run {q with event := .moveToAnotherAccount 200} =
      .ordinary ⟨true,false,false,true,
        [⟨1,⟨2013,1,4⟩,5,⟨10200,1⟩,⟨10200,1⟩,none⟩]⟩ := by decide +kernel

-- Regulation §1.1012-1(e)(10), example 7, uses both covered lots.
theorem covered_before_enrollment :
    let a := older 2011 2013 true
    let b := younger 2012 true
    let q := stocks a b
    saleBasis (CheckFederalStockBasis.run q) = some (5000,10000) ∧
    saleBasis (bill applied q a [a,b] (fifo [a,b] 5) false) = some (10000,5000) := by decide +kernel

-- Removing the election exhibits FIFO if the statutory start date controls.
theorem plan_2011 :
    let a := older 2011 2011 false
    let b := younger 2011 false
    saleBasis (CheckFederalStockBasis.run (stocks a b)) = some (10000,5000) ∧
    saleBasis (CheckFederalStockBasis.run
      (stocks {a with election := .noAverage} {b with election := .noAverage})) =
        some (5000,10000) := by decide +kernel

-- Preserve original acquisition dates for holding periods and FIFO.
-- These two readings differ only for plan stock outside RICs.
def underMethod (cfr : Bool) (s : Security) (l : Lot) : Lot :=
  if !cfr && plan s l && !company s && (poolElection s l).isNone &&
      l.currentPlan.any (fun p => p.dateAcquiredOrEnteredPlan.year ≤ 2011) then
    {l with election := .noAverage}
  else l

def planYear (l : Lot) :=
  ((l.currentPlan.map Plan.dateAcquiredOrEnteredPlan).getD l.acquired).year

def sameAccount (cfr : Bool) (s : Security) (a b : Lot) :=
  if plan s a && plan s b && !company s &&
      (poolElection s a).isNone && (poolElection s b).isNone &&
      canAverage s a && canAverage s b then
    a.owner == b.owner && a.custodian == b.custodian && a.account == b.account &&
      a.identicalSecurity == b.identicalSecurity &&
      a.coveredUnder6045gAndRegulations == b.coveredUnder6045gAndRegulations &&
      (cfr || (decide (planYear a < 2012) == decide (planYear b < 2012)))
  else sharesAccount s a b

def members (cfr : Bool) (q : Disposal) (a : Lot) :=
  (q.inventory.map (underMethod cfr q.security)).filter (sameAccount cfr q.security a)

def byDate (cfr : Bool) (q : Disposal) : Outcome Calculation :=
  match locate q.inventory q.poolMemberLot with
  | none => .needs missing
  | some raw =>
    let a := underMethod cfr q.security raw
    let pool := ReviewFederal.sortedByKey (fun l => l.acquired.stamp)
      (ReviewFederal.sortedByKey Lot.timeOrderWithinDay (members cfr q a))
    bill applied q a pool (tickets q pool a) (requested q a).isSome

def direct (cfr : Bool) (q : Disposal) : Outcome Calculation :=
  match locate q.inventory q.poolMemberLot with
  | none => .needs missing
  | some raw =>
    let a := underMethod cfr q.security raw
    let pool := ReviewFederal.mergeByKey (fun l => l.acquired.stamp)
      (ReviewFederal.mergeByKey Lot.timeOrderWithinDay (members cfr q a))
    let ids := requested q a
    bill prorated q a pool (ids.getD (cut pool 0 q.unitsRemoved)) ids.isSome

theorem disposal_dates (cfr : Bool) (q : Disposal) : byDate cfr q = direct cfr q := by
  have same (ls : List Lot) (n : Nat) : fifo ls n = cut ls 0 n := by
    simpa using consumes_earliest ls n 0
  cases e : locate q.inventory q.poolMemberLot <;>
    simp [byDate,direct,e,ReviewFederal.sorted_by_key_eq,tickets,same,share_price]

-- The existing input, calculation and proof remain usable. Divergence
-- records both readings, even if one of them still lacks required facts.
structure Reviewed where
  asAmended : Outcome Result
  regulation : Outcome Result
  priorEntry : Outcome Result
  deriving Repr, DecidableEq, Lean.ToJson

def reconcile (r : Reviewed) : Outcome Reviewed :=
  if r.asAmended ≠ r.regulation ∨ r.asAmended ≠ r.priorEntry then .special r
  else match r.asAmended with
    | .outside => .outside
    | .needs s => .needs s
    | .ordinary _ => .ordinary r
    | .special _ => .special r

def reviewedRun (x : CheckFederalCostBasis.Facts) : Outcome Reviewed :=
  let old := CheckFederalCostBasis.run x
  match x with
  | .identify q => reconcile
      ⟨attach .portions (byDate false q),attach .portions (byDate true q),old⟩
  | _ => reconcile ⟨old,old,old⟩

def reviewedPredict (x : CheckFederalCostBasis.Facts) : Outcome Reviewed :=
  let prior := predict x
  match x with
  | .identify q => reconcile
      ⟨attach .portions (direct false q),attach .portions (direct true q),prior⟩
  | _ => reconcile ⟨prior,prior,prior⟩

theorem complete_comparison (x : CheckFederalCostBasis.Facts) :
    reviewedRun x = reviewedPredict x := by
  have h : CheckFederalCostBasis.run x = predict x := all_facts x
  cases x <;> simp [reviewedRun,reviewedPredict,disposal_dates,h]

def methodLaw (x : CheckFederalCostBasis.Facts) (r : Outcome Reviewed) :=
  r = reviewedPredict x

theorem method_agrees (x : CheckFederalCostBasis.Facts) (r : Outcome Reviewed) :
    reviewedRun x = r ↔ methodLaw x r := by
  rw [complete_comparison]
  exact eq_comm

structure MethodInput where
  reviewBasis : CheckFederalCostBasis.Facts
  deriving Repr, Lean.ToJson, Lean.FromJson

def predictMethods (x : MethodInput) := reviewedPredict x.reviewBasis
def methodsLaw (x : MethodInput) := methodLaw x.reviewBasis
def methodsRun (x : MethodInput) := reviewedRun x.reviewBasis

theorem methods_agree (x : MethodInput) (r : Outcome Reviewed) :
    methodsRun x = r ↔ methodsLaw x r := method_agrees x.reviewBasis r

def methodRule := rule methodsLaw methodsRun methods_agree
  ⟨.identify (stocks (older 2011 2011 false) (younger 2011 false))⟩

theorem all_methods (x : MethodInput) :
    methodRule.run x = predictMethods x := complete_comparison x.reviewBasis

theorem single_account_protected (s : Security) (l : Lot) (cfr : Bool)
    (h : (poolElection s l).isSome) :
    underMethod cfr s l = l ∧ sameAccount cfr s l = sharesAccount s l := by
  constructor
  · cases e : poolElection s l <;> simp_all [underMethod]
  · funext b
    cases e : poolElection s l <;> simp_all [sameAccount]

theorem amended_declared_lots :
    let before := stocks (older 2011 2011 false) (younger 2011 false)
    let entry := stocks (older 2011 2013 true) (younger 2012 true)
    saleBasis (byDate false before) = some (5000,10000) ∧
    saleBasis (byDate true before) = some (10000,5000) ∧
    saleBasis (byDate false entry) = some (10000,5000) ∧
    saleBasis (byDate true entry) = some (10000,5000) ∧
    byDate false sample = CheckFederalStockBasis.run sample := by decide +kernel

end TaxLaw.IndependentBasis
