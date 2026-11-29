import TaxLaw.PolicyAcquisition
namespace TaxLaw.Insurers
open Lean SourceReading

-- Values of single investments after issuer aggregation, any allowed look-through
-- and valuation under the relevant regulations. Quarter.safeBasis is the
-- independently classified §851(b)(3) view of the same assets.
structure SeparateQuarter where
  investments : List Nat
  safeBasis : Option Funds.Quarter
  cureOrAlternateTestSatisfiedOrReliefGranted : Bool
  deriving Repr, ToJson, FromJson

-- Four linear-time subset optimizations, sharing the result on each suffix.
-- This version also reduces in the kernel.
private structure Peaks where
  one : Nat
  two : Nat
  three : Nat
  four : Nat

private def topSums : List Nat → Peaks
  | [] => ⟨0,0,0,0⟩
  | x::xs =>
    let t := topSums xs
    ⟨max t.one x, max t.two (x+t.one), max t.three (x+t.two), max t.four (x+t.three)⟩

def peak (xs : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => (topSums xs).one
  | 2 => (topSums xs).two
  | 3 => (topSums xs).three
  | _ => (topSums xs).four

private theorem recurrence (n x : Nat) (xs : List Nat) (hn : n < 4) :
    peak (x::xs) (n+1) = max (peak xs (n+1)) (x+peak xs n) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem bounds_every_group {xs ys : List Nat} (sub : ys.Sublist xs) (n : Nat) (h : n ≤ 4)
    (small : ys.length ≤ n) : ys.sum ≤ peak xs n := by
  induction sub generalizing n with
  | slnil => simp
  | cons x hs ih =>
    cases n with
    | zero => simpa [peak] using ih 0 h small
    | succ n =>
      rw [recurrence n x _ (by omega)]
      exact Nat.le_trans (ih _ h small) (Nat.le_max_left ..)
  | cons_cons x hs ih =>
    simp only [List.length_cons] at small
    cases n with
    | zero => omega
    | succ n =>
      rw [List.sum_cons,recurrence n x _ (by omega)]
      have b := ih n (by omega) (by omega)
      omega

theorem attainable_group (xs : List Nat) (n : Nat) (h : n ≤ 4) :
    ∃ ys, List.Sublist ys xs ∧ ys.length ≤ n ∧ ys.sum = peak xs n := by
  induction xs generalizing n with
  | nil =>
    refine ⟨[], .slnil, Nat.zero_le _, ?_⟩
    unfold peak; split <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨[],List.nil_sublist _,Nat.le_refl _,rfl⟩
    | succ n =>
      rw [recurrence n x _ (by omega)]
      by_cases hh : peak xs (n+1) ≥ x+peak xs n
      · obtain ⟨l,hl,hb,hs⟩ := ih (n+1) h
        exact ⟨l,.cons x hl,hb,by omega⟩
      · obtain ⟨l,hl,hb,hs⟩ := ih n (by omega)
        exact ⟨x::l,.cons_cons x hl,by simp; omega,by simp only [List.sum_cons]; omega⟩

def ordinaryDiversity (q : SeparateQuarter) :=
  let p := topSums q.investments
  let t := q.investments.sum
  0 < t && 100*p.one ≤ 55*t && 100*p.two ≤ 70*t && 100*p.three ≤ 80*t && 100*p.four ≤ 90*t
def withinLimit (xs : List Nat) (n pc : Nat) :=
  ∀ ys : List Nat, ys.Sublist xs → ys.length ≤ n → 100*ys.sum ≤ pc*xs.sum

private theorem all_iff (xs : List Nat) (n pc : Nat) (h : n ≤ 4) :
    withinLimit xs n pc ↔ 100*peak xs n ≤ pc*xs.sum := by
  constructor
  · intro ok
    obtain ⟨ys,hs,hn,hv⟩ := attainable_group xs n h
    rw [← hv]
    exact ok ys hs hn
  · intro ok ys hs hn
    have b := bounds_every_group hs n h hn
    omega

theorem acct_every_combination (q : SeparateQuarter) :
    ordinaryDiversity q = true ↔ q.investments.sum > 0 ∧
      withinLimit q.investments 1 55 ∧ withinLimit q.investments 2 70 ∧
      withinLimit q.investments 3 80 ∧ withinLimit q.investments 4 90 := by
  simp [ordinaryDiversity,all_iff,peak,and_assoc]
def safeQuarter (b : Funds.Quarter) :=
  Funds.coherent b && Funds.diversified b && 100*b.cashGovAndOtherRIC ≤ 55*Funds.assets b
def cured (q : SeparateQuarter) :=
  ordinaryDiversity q || q.safeBasis.any safeQuarter || q.cureOrAlternateTestSatisfiedOrReliefGranted

structure SeparateFund where
  pension818 : Bool
  earlierUncuredFailure : Bool
  quarters : List SeparateQuarter
  valueAndAvailableReliefEstablished : Bool
  deriving Repr, ToJson, FromJson

def establishedFund (x : SeparateFund) :=
  x.valueAndAvailableReliefEstablished && (x.pension818 ||
    (x.quarters.length == 4 && x.quarters.all (fun q => q.investments.sum > 0 &&
      !q.safeBasis.any (fun b => !Funds.coherent b || Funds.assets b != q.investments.sum))))
def retained (x : SeparateFund) (n : Nat) :=
  x.pension818 || (!x.earlierUncuredFailure && (x.quarters.take n).all cured)
def allPeriods (x : SeparateFund) := ([1,2,3,4] : List Nat).map (retained x)
def quarters (x : SeparateFund) : Except String (List Bool) :=
  if establishedFund x then .ok (allPeriods x) else .error "Establish 4 periods, valuations, look-through, applicable alternatives, 30-day grace rules and relief for any actual failure."

def segregated : Article "US:817" := ⟨direct establishedFund allPeriods⟩

theorem disqualification_continues (x : SeparateFund) (n : Nat) (h : retained x n = false)
    (m : Nat) (more : n ≤ m) : retained x m = false := by
  have pre : (x.quarters.take m).take n = x.quarters.take n := by simp [List.take_take,more]
  have pieces := List.take_append_drop n (x.quarters.take m)
  rw [pre] at pieces
  unfold retained at h ⊢
  rw [← pieces,List.all_append]
  grind

def fundTest (limit : Nat) (safe pension := false) : SeparateFund :=
  let other : SeparateQuarter := ⟨[35,30,14,10,7,4],none,false⟩
  let b : Funds.Quarter := ⟨55,[⟨25,2000⟩,⟨20,2000⟩],0,25,0,0⟩
  let varied : SeparateQuarter :=
    if safe then ⟨[55,25,20],some b,false⟩ else ⟨[limit,70-limit,10,10,10],none,false⟩
  ⟨pension,false,[other,varied,other,other],true⟩

structure Guaranteed where
  notVariable817 : Bool
  segregatedUnderStateRulesMarkedPeriodically : Bool
  lifeAnnuityOrEligiblePension : Bool
  annualReservesAtMarket : Bool
  surrenderOrFund : Bool
  basis : Nat
  lastBusinessDayFMV : Nat
def guaranteed (p : Guaranteed) :=
  p.notVariable817 && p.segregatedUnderStateRulesMarkedPeriodically &&
    p.lifeAnnuityOrEligiblePension && p.annualReservesAtMarket && p.surrenderOrFund
def repriced (p : Guaranteed) := ((p.lastBusinessDayFMV:Int)-p.basis,p.lastBusinessDayFMV)
def markedContracts : Article "US:817A" :=
  ⟨direct guaranteed (fun p => (repriced p,"ordinary character; take applicable market adjustment into account"))⟩

structure ReservePoint where
  netSurrenderValue : Nat
  methodReserve : Nat
  statutoryLimit : Nat
  separatelyAccountedVariablePortion : Option Nat
  premiumRequiredInIncome : Bool
  deriving Repr, ToJson, FromJson

def taxReserve (p : ReservePoint) :=
  let f := p.netSurrenderValue
  let r := p.methodReserve
  let determined := match p.separatelyAccountedVariablePortion with
    | none => max (100*f) (centTax r 9281)
    | some v =>
      let floor := max f v
      100*floor+centTax (r-floor) 9281
  if p.premiumRequiredInIncome then min (100*p.statutoryLimit) determined else 0

theorem cannot_overreserve (x : ReservePoint) :
    taxReserve x ≤ 100*x.statutoryLimit ∧
    (x.premiumRequiredInIncome = false → taxReserve x = 0) := by
  by_cases b : x.premiumRequiredInIncome = true <;> simp [taxReserve,b,Nat.min_le_left]

-- Signed change, in cents. §817 removes only the amount reflected in
-- reserves. Corresponding changes in the asset basis are accounted for separately.
def movement (opening closing prorationBase : Nat) (reflectedVariableChange : Int) :=
  (closing:Int) - opening - 30*prorationBase - 100*reflectedVariableChange
def variableBasis (starting : Nat) (reflected : Int) := (starting:Int)+reflected
def drdShare (full ordinary : Nat) := 100*full + 70*ordinary

def preparing : Article "US:807" := ⟨direct (fun _ => true) taxReserve⟩
def prorating : Article "US:812" :=
  ⟨direct (fun year : Nat => year ≥ 2018) (fun _ => (70,30))⟩

theorem asset_not_duplicated (opening closing benefits basis : Nat) (change : Int) :
    movement opening closing benefits change + 100*variableBasis basis change =
    movement opening closing benefits 0 + 100*(basis:Int) := by unfold movement variableBasis; omega
theorem mark_and_sale (p : Guaranteed) (sold : Nat) :
    (repriced p).1 + ((sold:Int)-(repriced p).2) = (sold:Int)-p.basis := by unfold repriced; omega

end TaxLaw.Insurers
