import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShareHistory

namespace TaxLaw.CheckFederalStartupGains
open Lean StatutoryCheck

open California (Date)
open CheckFederalShareHistory
open CheckFederalIssuer (test eligibility qualification)

-- All gains taxable in a 2025-starting year necessarily use the
-- legacy holding test. The 2025 issue-size change is separate.
def mature (q : Stock) (last : Date) :=
  decide (last.stamp > (exclusionStart q).stamp + 50000)

theorem new_stock_not_mature (q : Stock) (day : Date)
    (h : 20250704 < (exclusionStart q).stamp) (y : day.stamp ≤ 20261231) :
    mature q day = false ∧ QSBS.tier (exclusionStart q).stamp day.stamp = .unavailable := by
  have := QSBS.new_holding (exclusionStart q).stamp day.stamp h
  simp only [mature,decide_eq_false_iff_not]
  grind

def offsetPermitted (q : Stock) :=
  (earliest q.positions).all (fun h => mature q h.day && h.electionToRecognizeFirstDayFMV)

-- Apply the §1397C(b) zone test ignoring termination of designation.
-- The historical five-year safe harbor is subject to a built-in-gain
-- ceiling. Only gain attributable through December 31, 2018 counts.
inductive Zone where
  | outsideOrDistrictOfColumbia
  | throughDisposition (gainThrough2018Cents : Nat)
  | businessCeased (when : Date) (gainAtCessationCents gainThrough2018Cents : Nat)
  deriving Repr, ToJson, FromJson

def bonusLimit (actual : Date) (z : Zone) :=
  if actual.stamp ≤ 20001221 || actual.stamp > 20090217 then 0 else match z with
    | .outsideOrDistrictOfColumbia => 0
    | .throughDisposition n => n
    | .businessCeased day c n => if day.stamp ≥ actual.stamp+50000 then min c n else 0

def zoneAmount (actual : Date) (z : Zone) : Nat :=
  if actual.stamp > 20001221 ∧ actual.stamp < 20090218 then match z with
  | .outsideOrDistrictOfColumbia => 0
  | .throughDisposition n => n
  | .businessCeased d c n => if d.stamp < actual.stamp+50000 then 0 else min n c
  else 0

theorem designated_gain (actual : Date) (z : Zone) : bonusLimit actual z = zoneAmount actual z := by
  cases z <;> simp [bonusLimit,zoneAmount,Nat.min_comm] <;> grind

structure Lot where
  stock : Stock
  basis : BasisHistory
  sold : Date
  proceedsCents : Nat
  deferredElsewhereCents : Nat
  zone : Zone
  deriving Repr, ToJson, FromJson

def realized (x : Lot) := x.proceedsCents - trueBasis x.basis
def recognized (x : Lot) := realized x - x.deferredElsewhereCents
def available (x : Lot) :=
  permittedGain x.stock (x.proceedsCents-qualifiedBasis x.stock.issued.origin x.basis-x.deferredElsewhereCents)

-- The dollar limb can end in half a cent after a joint-return
-- allocation. Keep the amount of gain taken into account in that unit.
structure Rates where
  half : Nat := 0
  zone : Nat := 0
  threeQuarters : Nat := 0
  full : Nat := 0
  deriving Repr, DecidableEq, ToJson, FromJson

def Rates.total (r : Rates) := r.half+r.zone+r.threeQuarters+r.full

def shares (x : Lot) : Rates :=
  let q := 2*available x
  let day := (exclusionStart x.stock).stamp
  if day > 20100927 then {full := q}
  else if day > 20090217 then {threeQuarters := q}
  else
    let z := min q (2*bonusLimit (issueDay x.stock) x.zone)
    ⟨q-z,z,0,0⟩

noncomputable def percentages (x : Lot) : Rates :=
  let day := (exclusionStart x.stock).stamp
  let taxable := x.proceedsCents-(x.deferredElsewhereCents+qualifiedBasis x.stock.issued.origin x.basis)
  let q := capitalEligible x.stock taxable
  if day ≤ 20090217 then
    let zone := zoneAmount (issueDay x.stock) x.zone
    ⟨2*(q-zone),2*min zone q,0,0⟩
  else if day ≤ 20100927 then ⟨0,0,q*2,0⟩ else ⟨0,0,0,q*2⟩

theorem by_acquisition (x : Lot) : shares x = percentages x := by
  have ord : x.proceedsCents - qualifiedBasis x.stock.issued.origin x.basis - x.deferredElsewhereCents =
      x.proceedsCents - (x.deferredElsewhereCents + qualifiedBasis x.stock.issued.origin x.basis) := by omega
  simp only [shares,percentages,available,pass_through_limit,designated_gain,ord]
  grind

structure Columns where
  adjustedOriginalCents : Nat := 0
  totalRecognizedCents : Nat := 0
  gain : Rates := {}
  deriving Repr, DecidableEq, ToJson

def analyze (x : Lot) : Option Columns := do
  let base := {totalRecognizedCents := recognized x : Columns}
  if !path x.stock then return base
  let q ← test x.stock.issued (testThrough x.stock x.sold)
  if !q then return base
  let long := mature x.stock x.sold
  let includeBasis := x.stock.passThrough.isNone || (long && available x > 0)
  let amount := if includeBasis then issueBasis x.stock.issued.origin x.basis else 0
  let rates := if long && offsetPermitted x.stock then shares x else {}
  return ⟨amount,recognized x,rates⟩

noncomputable def required (x : Lot) : Option Columns := by
  classical
  let qualified := eligibility x.stock.issued (testThrough x.stock x.sold)
  let long := x.sold.stamp > (exclusionStart x.stock).stamp+50000
  let noSale := (some ⟨0,recognized x,{}⟩ : Option Columns)
  exact if entitled x.stock then match qualified with
    | none => none
    | some false => noSale
    | some true =>
      let gain := if long ∧ offsetPermitted x.stock = true then percentages x else {}
      let basis := if x.stock.passThrough.isSome ∧ (¬long ∨ available x = 0)
        then 0 else issueBasis x.stock.issued.origin x.basis
      some ⟨basis,recognized x,gain⟩
    else noSale

theorem lot_exact (x : Lot) : analyze x = required x := by
  classical
  simp only [analyze,required,← path_exact,qualification,by_acquisition,mature]
  cases a : path x.stock <;> simp
  cases b : eligibility x.stock.issued (testThrough x.stock x.sold) <;> simp
  rename_i q
  cases q <;> simp
  cases x.stock.passThrough <;> simp <;> grind

def combine (a b : Columns) : Columns :=
  ⟨a.adjustedOriginalCents+b.adjustedOriginalCents,a.totalRecognizedCents+b.totalRecognizedCents,
   ⟨a.gain.half+b.gain.half,a.gain.zone+b.gain.zone,
     a.gain.threeQuarters+b.gain.threeQuarters,a.gain.full+b.gain.full⟩⟩

def aggregate (xs : List Lot) : Option Columns :=
  (xs.mapM analyze).map (fun as => as.foldr combine {})

def sums (as : List Columns) : Columns :=
  let sum := fun (f : Columns → Nat) => (as.map f).sum
  ⟨sum Columns.adjustedOriginalCents,sum Columns.totalRecognizedCents,
    ⟨sum (·.gain.half),sum (·.gain.zone),sum (·.gain.threeQuarters),sum (·.gain.full)⟩⟩

theorem sum_columns (xs : List Columns) : xs.foldr combine {} = sums xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [combine,sums,ih]

theorem annual_aggregation (xs : List Lot) :
    aggregate xs = (xs.mapM required).map sums := by
  rw [aggregate,funext lot_exact]
  simp only [sum_columns]

def lotOK (first last : Date) (t : Lot) :=
  recordDates t.stock t.sold && first.stamp ≤ t.sold.stamp && t.sold.stamp ≤ last.stamp &&
    basisOK t.basis && t.deferredElsewhereCents ≤ realized t &&
    match t.zone with
    | .businessCeased d .. => d.valid && (issueDay t.stock).stamp ≤ d.stamp && d.stamp ≤ t.sold.stamp
    | _ => true

def founder : Lot :=
  ⟨⟨CheckFederalIssuer.founderIssue,[],none,none,[]⟩,⟨10000000,0,0,[],0,0⟩,
    ⟨2025,11,1⟩,1270000000,0,.outsideOrDistrictOfColumbia⟩

theorem floor_and_stock_period :
    (analyze founder).map (·.gain.full) = some 2520000000 ∧
    offsetPermitted {founder.stock with positions := [⟨.identicalShort,⟨2020,12,1⟩,true,true⟩]} = false ∧
    offsetPermitted {founder.stock with positions := [⟨.identicalShort,⟨2020,12,2⟩,true,true⟩]} = true ∧
    issueBasis .nonStockProperty ⟨100,1000,10,[(120,400)],0,0⟩ = 990 ∧
    qualifiedBasis .nonStockProperty ⟨100,1000,10,[(120,400)],0,0⟩ = 1390 := by decide +kernel

end TaxLaw.CheckFederalStartupGains
