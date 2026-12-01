import TaxLaw.StatutoryCheck
import TaxLaw.CarryPeriods

namespace TaxLaw.CheckFederalCarry
open Lean StatutoryCheck

open Capital (Gains)
open TaxCode.Individual (Filing)
open Periods

/-- 2025 amounts in dollars. Entries described as fifths preserve the
    exact 40/60 division of a whole-dollar carryback. -/
def unused (s l : Int) : Gains :=
  ⟨((-s).toNat - l.toNat : Nat), ((-l).toNat - s.toNat : Nat)⟩

theorem unused_exact (s l : Int) : History.unabsorbed ⟨s,l⟩ = unused s l := by
  simp only [History.unabsorbed,unused,Gains.mk.injEq]
  omega

/-- Fill each prefix of the statutory three-year window, then take
    consecutive differences. No later year can displace an earlier one. -/
def chronological (w : Window Nat) (loss : Nat) : Window Nat :=
  let first := min loss w.thirdPrior
  let two := min loss (w.thirdPrior+w.secondPrior)
  ⟨first,two-first,min loss w.sum - two⟩

theorem returns_in_order (w : Window Nat) (n : Nat) : absorb w n = chronological w n := by
  simp only [absorb,chronological,Window.sum,Window.mk.injEq]
  omega

def nonForeign (k : Taken) : Bool := !k.foreignGovernmentOrInstrumentality || !k.byTaking
def expropriations (losses : List Taken) :=
  let foreign := losses.filter (fun k => !nonForeign k)
  (foreign.map (·.directLossIncluded)).sum + (foreign.map (·.worthlessSecuritiesLoss165g1Included)).sum

theorem takings_exact (ks : List Taken) : (ks.map expropriated).sum = expropriations ks := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons,List.sum_cons,ih,expropriations,List.filter_cons]
    simp only [nonForeign,expropriated]
    rcases k with ⟨u,v,g,r⟩
    cases u <;> cases v <;> simp <;> omega

def beforeCorp (y : Receives) : Nat :=
  match y.kind with
  | .ric | .reit => 0
  | .ordinary => min y.roomBeforeNOL y.gainBeforeLossAndLater

theorem earlier_targets (y : Receives) : backRoom false y = beforeCorp y := by
  cases h : y.kind <;> simp [backRoom,beforeCorp,h,Nat.min_comm]

/-- §§1212(a)(1),(2). The domestic and foreign tranches are treated
    as short-term losses. Here k counts *completed* later tax years. -/
def allocation (k : Nat) (t : Tranches) (room : Nat) : Next :=
  let normal := if k < 5 then min t.ordinary room else 0
  let foreign := if k < 10 then min t.foreign (room-normal) else 0
  let exp1 := if k ≥ 4 then t.ordinary - normal else 0
  let exp2 := if k ≥ 9 then t.foreign - foreign else 0
  ⟨⟨normal,foreign⟩,⟨t.ordinary-normal-exp1,t.foreign-foreign-exp2⟩,⟨exp1,exp2⟩⟩

theorem limited_periods (k : Nat) (t : Tranches) (g : Nat) :
    advance (k+1) t g = allocation k t g := by
  unfold advance allocation
  have a : (0 < k+1 ∧ k+1 ≤ 5) ↔ k < 5 := by omega
  have b : (0 < k+1 ∧ k+1 ≤ 10) ↔ k < 10 := by omega
  have c : k+1 < 5 ↔ ¬k ≥ 4 := by omega
  have d : k+1 < 10 ↔ ¬k ≥ 9 := by omega
  simp only [a,b,c,d,Next.mk.injEq,Tranches.mk.injEq, Nat.min_comm]
  by_cases e : 4 ≤ k <;> by_cases f : 9 ≤ k <;> simp [e,f]

def subsequent (k : Nat) (t : Tranches) : List Future → List Next
  | [] => []
  | y::ys =>
    let capacity := y.gainBeforeThisAndLater - y.ricLaterLoss.getD 0
    let r := allocation k t capacity
    r :: subsequent (k+1) r.remaining ys

theorem future_exact (ys : List Future) (k : Nat) (t : Tranches) :
    forward (k+1) t ys = subsequent k t ys := by
  induction ys generalizing k t with
  | nil => rfl
  | cons _ _ ih => simp [forward, subsequent, limited_periods,ricCapacity,ih]

def statuteCompany (x : CompanyLoss) : CompanyEffect :=
  let short := x.gainsIncludingOrdinaryCarry.short + x.included1212a1
  let long := x.gainsIncludingOrdinaryCarry.long
  let loss := (-short-long).toNat
  let ordinary := loss - expropriations x.foreignLosses
  let paid := chronological (x.earlier.map beforeCorp) ordinary
  let t := Tranches.mk (ordinary - paid.sum) (loss-ordinary)
  if loss = 0 then .none
  else if x.kind = .ric then .firstDay (unused short long)
  else .carryYears ⟨paid,t⟩ (subsequent 0 t x.later)

theorem company_exact (x : CompanyLoss) : company false x = statuteCompany x := by
  have h : ownLoss x = (-(x.gainsIncludingOrdinaryCarry.short + x.included1212a1) -
    x.gainsIncludingOrdinaryCarry.long).toNat := by unfold ownLoss; omega
  have eq₁ (a b : Nat) : a - min a b = a - b := by omega
  have eq₂ (a b : Nat) : a - (a-b) = min a b := by omega
  have hc := funext earlier_targets
  have next (t) := future_exact x.later 0 t
  simp only [company,standardCompany,scheduled,ricFirstDay,statuteCompany, h, unused_exact,
    returns_in_order,takings_exact,hc,eq₁,eq₂]
  rw [next]

def standardCap (x : PersonLoss) := if x.filing = .mfs then 1500 else 3000

/-- §1212(b)(2). TI includes this year's capital loss and may be
    negative. Include the deduction actually allowed by §151. -/
def shortAddition (x : PersonLoss) :=
  let used := min (standardCap x) (-(x.g.short+x.g.long)).toNat
  let restored := x.incomeBeforeFloor + used + x.deduction151OrInLieu
  min restored.toNat used

theorem short_addition (x : PersonLoss) :
    History.absorbed x.filing x.g x.basis = (shortAddition x : Int) := by
  unfold History.absorbed PersonLoss.basis shortAddition standardCap Gains.taxed Capital.lossLimit
  by_cases h : x.filing = .mfs <;> simp only [beq_iff_eq,h,↓reduceIte] <;> omega

def agreementBackLimit (x : PersonLoss) :=
  let priorToElection := unused (x.g.short+shortAddition x) x.g.long
  let onlyContracts := (-x.contractNet).toNat - standardCap x
  min (priorToElection.short.toNat+priorToElection.long.toNat) onlyContracts

theorem election_limit (x : PersonLoss) : limitBack x = agreementBackLimit x := by
  have h : Capital.lossLimit x.filing = (standardCap x : Int) := by
    unfold standardCap Capital.lossLimit
    by_cases q : x.filing = .mfs <;> simp [q]
  simp only [agreementBackLimit,limitBack,h,nextYear,History.character_order,short_addition,unused_exact,unused]
  omega

def onlyEarlier (t : ContractYear) :=
  min t.roomBeforeNOL (min t.totalGainNet t.gain1256)

def statuteBack (x : PersonLoss) : Window Nat :=
  if x.elected && !x.estateOrTrust then chronological (x.earlier.map onlyEarlier) (agreementBackLimit x)
  else ⟨0,0,0⟩

theorem considered_back (x : PersonLoss) :
    (if backAllowed false x then absorb (x.earlier.map contractRoom) (limitBack x)
      else ⟨0,0,0⟩) = statuteBack x := by
  have hr : contractRoom = onlyEarlier := by funext y; unfold contractRoom onlyEarlier; omega
  simp only [backAllowed,statuteBack,returns_in_order,hr,election_limit]
  cases x.elected <;> cases x.estateOrTrust <;> simp
  intro zero
  simp [chronological,zero]

def mix (n : Nat) : Gains := ⟨(n : Int)*2,(n : Int)*3⟩

def statutePerson (x : PersonLoss) : PersonEffect :=
  let w := statuteBack x
  let s := x.g.short*5+5*shortAddition x+w.sum*2
  let l := x.g.long*5+w.sum*3
  ⟨w,w.map mix,unused s l⟩

theorem owner_exact (x : PersonLoss) : person false x = statutePerson x := by
  have h : person false x = afterCarryback x (statuteBack x) := by
    rw [← considered_back x]
    unfold person elected
    split <;> rfl
  have hf : fractions = mix := by funext k; simp [fractions,mix]; omega
  simp only [h,afterCarryback,statutePerson,hf,mix,short_addition,unused_exact,PersonEffect.mk.injEq,true_and]
  congr 1 <;> omega

/-- Missing segments denote absence of those items, not lost records.
    Mixed portfolios need a trace of the §1256 share of the remainder. -/
structure Owner where
  filingOrEstateTrust : Option Filing
  contracts1256 : Option Gains
  otherItems : Option Gains
  taxableIncomeBeforeFloor : Int
  deduction151OrInLieu : Nat
  election6781D : Bool
  earlier : Window ContractYear
  mixedContractRemainderFifths : Option (Nat × Nat)
  deriving Repr, ToJson, FromJson

def account (o : Owner) : PersonLoss :=
  let c := o.contracts1256.getD {}
  let g := o.otherItems.getD {}
  ⟨o.filingOrEstateTrust.getD .single,⟨c.short+g.short,c.long+g.long⟩,o.taxableIncomeBeforeFloor,
   o.deduction151OrInLieu,o.filingOrEstateTrust.isNone,o.election6781D,c.short+c.long,o.earlier⟩

def taggedRemainder (o : Owner) (a : PersonEffect) : Option (Nat × Nat) :=
  let pair := (a.nextFifths.short.toNat,a.nextFifths.long.toNat)
  if o.filingOrEstateTrust.isNone || o.contracts1256.isNone || pair == (0,0) then some (0,0)
  else if o.otherItems.isNone then some pair
  else o.mixedContractRemainderFifths.filter (fun (s,l) => s ≤ pair.1 && l ≤ pair.2)

inductive Books where
  | company (facts : CompanyLoss)
  | owner (facts : Owner)
  deriving Repr, ToJson, FromJson

inductive Transfers where
  | company (schedule : CompanyEffect)
  | owner (amounts : PersonEffect) (contractsShortAndLongFifths : Nat × Nat)
  deriving Repr, ToJson, DecidableEq

def tracingNeeded := "Short and long remainders attributable to section 1256 losses within the mixed carryover"

def run : Books → Outcome Transfers
  | .company x =>
    let c := company false x
    match c with
    | .none => .outside
    | .firstDay .. => .special (.company c)
    | .carryYears .. => .ordinary (.company c)
  | .owner x =>
    let a := account x
    let o := person false a
    if a.g.short+a.g.long ≥ 0 then .outside
    else match taggedRemainder x o with
    | none => .needs tracingNeeded
    | some t => if o.backDollars.sum > 0 then .special (.owner o t) else .ordinary (.owner o t)

def law (x : Books) (y : Outcome Transfers) : Prop :=
  match x with
  | .company c =>
    match statuteCompany c with
    | .none => y = .outside
    | .firstDay g => y = .special (.company (.firstDay g))
    | .carryYears s f => y = .ordinary (.company (.carryYears s f))
  | .owner p =>
    let a := account p
    if -a.g.short > a.g.long then
      let o := statutePerson a
      match taggedRemainder p o with
      | none => y = .needs tracingNeeded
      | some t => if o.backDollars.sum = 0 then y = .ordinary (.owner o t) else y = .special (.owner o t)
    else y = .outside

theorem agrees (x : Books) (y : Outcome Transfers) : run x = y ↔ law x y := by
  cases x with
  | company c => simp only [run,law,company_exact]; cases statuteCompany c <;> exact eq_comm
  | owner o =>
    simp only [run,law,owner_exact]
    cases taggedRemainder o (statutePerson (account o)) <;> simp <;> grind

def regulated : Owner :=
  ⟨some .single, some ⟨-10000,-15000⟩,none,90000,0,true,
    ⟨⟨5100,2500,9000⟩,⟨8700,8700,7900⟩,⟨4500,7800,6300⟩⟩,none⟩

theorem carry_tags_income_floor_and_election :
    (statuteBack (account regulated)) = ⟨2500,7900,4500⟩ ∧
    taggedRemainder regulated (person false (account regulated)) = some (5200,30300) ∧
    shortAddition {account regulated with incomeBeforeFloor := -8000, deduction151OrInLieu := 6000} = 1000 ∧
    statuteBack (account {regulated with filingOrEstateTrust := none}) = ⟨0,0,0⟩ := by decide +kernel

def carry : Rule := rule law run agrees (.owner regulated)
-- "Net capital loss" in §1212(c)(4)(A) is defined by §1222(10).
-- Apply §1211 before comparing the contract-only and mixed records.
theorem small_contract_loss_with_other_losses :
    let o := { regulated with contracts1256 := some ⟨-800,-1200⟩, otherItems := some ⟨-10000,0⟩ }
    limitBack (account o) = 0 ∧
    limitBack (account {o with filingOrEstateTrust := some .mfs}) = 500 := by decide +kernel

end TaxLaw.CheckFederalCarry
