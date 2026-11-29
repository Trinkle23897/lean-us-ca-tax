import TaxLaw.RateBasis
import California.Fiduciary

namespace TaxLaw.Taxable
open SourceReading TaxCode.Individual California Lean

-- §17041.5 covers chartered and unchartered local bodies and
-- places no residency condition on the person whose income is taxed.
structure LocalLevy where
  byEnumeratedLocalBody : Bool
  imposedCollectedOrCausedOnAnyPersonalIncome : Bool
  otherwiseAuthorizedBusinessLicenseMeasuredByGrossReceipts : Bool

def prohibits (p : LocalLevy) :=
  p.byEnumeratedLocalBody && p.imposedCollectedOrCausedOnAnyPersonalIncome &&
    !p.otherwiseAuthorizedBusinessLicenseMeasuredByGrossReceipts

def noLocalIncome : Article "CA:17041.5" :=
  ⟨direct (fun _ => true) prohibits⟩

theorem business_license (p : LocalLevy) :
    prohibits {p with otherwiseAuthorizedBusinessLicenseMeasuredByGrossReceipts := true} = false := by
  simp [prohibits]

-- Unit = 1/1000 dollar for 'scale = 1', 1/2000 dollar for
-- 'scale = 2'. Tax on x dollars or x half-dollars respectively.
-- No intermediate base, table, or full-dollar rounding allowed.
def marginal (scale : Int) (rows : List Band) (x : Int) : Int :=
  match rows with
  | [] => 0
  | b::rest =>
    let edge := scale*b.lower
    (max 0 (x-edge))*b.rate + marginal scale rest (min edge x)

theorem twice_half (x : Int) :
    marginal 1 (bands .mfj) x = marginal 2 (bands .single) x ∧
    marginal 1 (bands .qss) x = marginal 2 (bands .single) x := ⟨rfl,rfl⟩

theorem not_twice_rounded :
    regularTax .mfj 150002 ≠ 2*regularTax .single 75001 := by decide +kernel

def joint : Article "CA:17045" :=
  ⟨direct (fun x : Filing × Nat => x.1 == .mfj || x.1 == .qss)
    (fun x => (marginal 2 (bands .single) x.2, regularTax x.1 x.2))⟩

-- During a nonresident interval, recompute deferred, suspended
-- and carryover items on an all-nonresident prior-year basis.
structure DualSource where
  worldWithAllResidentHistory : Int
  currentResidentInterval : Int
  currentSourcedNonresidentInterval : Int
  sourcedDeferredAndSuspendedNonresidentHistory : Int
  residentIntervalNOL : Nat
  nonresidentSourceNOL : Nat

def columnsCA (s : DualSource) :=
  (s.worldWithAllResidentHistory,
   s.currentResidentInterval+s.currentSourcedNonresidentInterval+s.sourcedDeferredAndSuspendedNonresidentHistory,
   s.residentIntervalNOL+s.nonresidentSourceNOL)

def caRateAmount (worldTax worldTaxable stateTaxable : Int) :=
  portion stateTaxable (if worldTaxable ≤ 0 then 0 else nearest (worldTax * 10000) worldTaxable)

theorem applied_nonresident (p : California.Source) (a d w i m t : Int) :
    let r := allocate (.nonresident p) a d w i m t
    r.regular = caRateAmount w (pos (a-d)) r.taxable ∧
    r.regular = (allocate (.partYear p) a d w i m t).regular := ⟨rfl,rfl⟩

inductive StateQuery where
  | individual (f : Filing) (worldTaxable : Nat) (stateTaxableIfNotFullResident : Option Nat)
  | trustEstateCommonFund (taxable : Nat)
  | apportion (s : DualSource)
  | family (t : FamilyTax)
  | elect (q : Election)
  | recompute (juneToJuneBasisPoints : Int) (previous : List Nat)
  | printedBase (head : Bool) (year : Nat)

inductive StateReply where
  | regularDollars (tax : Int)
  | bases (world ca : Int) (nolLimit : Nat)
  | parent (amount : Option ParentAmounts)
  | dirByAugust1AndFTBReindexesFrom1988 (next : List Nat)
  | baseAndMarginalsBeforeIndexAndConstitution (tops bps : List Nat) (surtax : Bool)

def inCalifornia : StateQuery → StateReply
  | .individual f ti state =>
    let w := regularTax f ti
    .regularDollars ((state.map (fun taxable => caRateAmount w ti taxable)).getD w)
  | .trustEstateCommonFund ti => .regularDollars (schedule (bands .single) ti)
  | .apportion p =>
    let (w,s,l) := columnsCA p
    .bases w s l
  | .family p => .regularDollars (allocation p)
  | .elect q => .parent (elect true q)
  | .recompute bp previous => .dirByAugust1AndFTBReindexesFrom1988
      (previous.map fun n => Definitions.indexCA n bp)
  | .printedBase head y =>
    let edges := if head then [7300,17300,22300,27600,32600] else [3650,8650,13650,18950,23950]
    let added := if y == 2009 || y == 2010 then 25 else 0
    .baseAndMarginalsBeforeIndexAndConstitution edges ([100,200,400,600,800,930].map (· + added)) false

def stateRates : Article "CA:17041" := ⟨direct (fun _ => true) inCalifornia⟩

-- A nongrantor fiduciary, after income/distribution adjustments.
-- This comparison includes federal §1411 and regular tax. Other
-- federal liabilities, credits and special regimes must be absent.
structure TrustInput where
  income : Gains
  agi67e : Int
  undistributedInvestmentIncome : Nat
  state : Fiduciary.Return541
  ordinaryNongrantorNoOtherUSTaxOrCredits : Bool
  deriving Repr, ToJson, FromJson

structure TrustOutput where
  usCents : Nat
  usRounded : Int
  usNIIT : Int
  state : Int
  combined : Int
  deriving Repr, ToJson, DecidableEq

def trustTaxes (p : TrustInput) : TrustOutput :=
  let cents := estateRate p.income
  let dollars := nearest cents 100
  let niit := Investment.due (.trust p.agi67e 0 false) p.undistributedInvestmentIncome
  let state := Fiduciary.tax541 {p.state with disabilityAGI? := some p.agi67e}
  ⟨cents,dollars,niit,state,dollars+niit+state⟩

def withTrust (p : TrustInput) : Except String TrustOutput := do
  if !p.state.disabilityAGI?.all (fun a => a == p.agi67e) then
    throw "Use the same IRC 67(e) income for NIIT and the California disability trust credit."
  if !p.ordinaryNongrantorNoOtherUSTaxOrCredits || p.state.esbtSIncome != 0 ||
     p.income.electedGainAsInvestmentIncome != 0 then
    throw "Verify adjusted taxable income, allocations, no federal AMT, credits or special income regimes"
  return trustTaxes p

def trustExample (pref : Bool) : TrustInput :=
  {income := ⟨60000,0,if pref then 60100 else 0,0,0,0⟩, agi67e := 60000,
   undistributedInvestmentIncome := 60100,
   state := {kind:=.trust,finalDistribution:=false,taxable:=60100,esbtSIncome:=0,schedulePIncome:=60100}, ordinaryNongrantorNoOtherUSTaxOrCredits := true}

theorem unchanged_state_and_niit (p : TrustInput) (g : Gains) :
    (trustTaxes {p with income := g}).state = (trustTaxes p).state ∧
    (trustTaxes {p with income := g}).usNIIT = (trustTaxes p).usNIIT := ⟨rfl,rfl⟩

end TaxLaw.Taxable
