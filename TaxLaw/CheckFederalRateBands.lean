import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalOrdinary

namespace TaxLaw.CheckFederalRateBands
open Lean StatutoryCheck

open TaxCode.Individual (Filing)
open TaxCode.Forms.ScheduleD
open CheckFederalOrdinary (Owner ordinary ordinaryDue wholeDollars)

-- RP 2024-40 §§2.01 and 2.03, in increasing order. The last
-- two entries are the capital-gain ceilings.
def published : Option Filing → List Nat
  | none => [3150,11450,15650,3250,15900]
  | some .mfj | some .qss => [23850,96950,206700,394600,501050,751600,96700,600050]
  | some .hoh => [17000,64850,103350,197300,250500,626350,64750,566700]
  | some .single => [11925,48475,103350,197300,250525,626350,48350,533400]
  | some .mfs => [11925,48475,103350,197300,250525,375800,48350,300000]

theorem indexed_edges (o : Option Filing) : Taxable.official o = published o := by
  cases o with
  | none => decide +kernel
  | some f => cases f <;> decide +kernel

structure Mix where
  capital : Nat := 0
  qualifiedDividends : Nat := 0
  collectiblesAnd1202 : Nat := 0
  unrecaptured1250 : Nat := 0
  deriving Repr, DecidableEq, ToJson, FromJson

def form (f : Filing) (income : Nat) (m : Mix) : Inputs :=
  ⟨f,income,m.qualifiedDividends,m.capital,m.collectiblesAnd1202,m.unrecaptured1250⟩

structure Bands where
  ordinaryDollars : Nat
  atZero : Nat
  at15 : Nat
  at20 : Nat
  at25 : Nat
  at28 : Nat
  deriving Repr, DecidableEq, ToJson

def scheduleD (i : Inputs) : Bands :=
  ⟨(w21 i).toNat,(w22 i).toNat,(w30 i).toNat,(w33 i).toNat,(w39 i).toNat,(w42 i).toNat⟩

def sectionH (i : Inputs) : Bands :=
  ⟨(amtA i).toNat,(amtB i).toNat,(amtC i).toNat,(amtD i).toNat,(amtE i).toNat,(amtF i).toNat⟩

theorem worksheet_layers (f : Filing) (t : Nat) (m : Mix) :
    scheduleD (form f t m) = sectionH (form f t m) := by
  let i := form f t m
  change scheduleD i = sectionH i
  have ht : 0 ≤ i.ti := Int.natCast_nonneg _
  have hq : 0 ≤ i.qd := Int.natCast_nonneg _
  have hn : 0 ≤ i.ncg0 := Int.natCast_nonneg _
  have hr : 0 ≤ i.r28 := Int.natCast_nonneg _
  have hu : 0 ≤ i.u1250 := Int.natCast_nonneg _
  unfold scheduleD sectionH
  rw [L21 i ht hq hn,L22 i ht hq hn,L30 i ht hq hn,L42 i ht hq hn hr hu]
  by_cases h : w1 i = w32 i
  · obtain ⟨d,e,_⟩ := skip_ok i ht hq hn hr hu h
    simp [w33,w39,h,d,e]
  · rw [L33 i ht hq hn h]
    by_cases e : i.u1250 = 0
    · have k : amtE i = 0 := by unfold amtE; omega
      simp [w39,e,k]
    · rw [L39 i ht hq hn e h]

-- 1041 Schedule D worksheet, lines 10 to 40. Use the estate and
-- trust cutoffs, including 11,450 as the last dollar below 25%.
def form1041 (t : Nat) (m : Mix) : Bands :=
  let line10 := m.capital+m.qualifiedDividends
  let line13 := line10-min m.capital (m.collectiblesAnd1202+m.unrecaptured1250)
  let line14 := t-line13
  let line15 := min t 3250
  let line18 := max (t-line10) (min line14 (min t 11450))
  let line19 := line15-min line14 line15
  let line20 := min t line13
  let line26 := min (line20-line19) (min t 15900-(line18+line19))
  let twenty := line20-(line19+line26)
  let special := min m.unrecaptured1250 m.capital - (line10+line18-t)
  let residual := t-(line18+line19+line26+twenty+special)
  ⟨line18,line19,line26,twenty,special,residual⟩

def trustH (t : Nat) (m : Mix) : Bands :=
  let g := m.capital+m.qualifiedDividends
  let reduced := (m.capital-(m.unrecaptured1250+m.collectiblesAnd1202))+m.qualifiedDividends
  let cap := min reduced t
  let a := max (t-g) (min 11450 (t-reduced))
  let b := min cap ((min t 3250)-(t-reduced))
  let c := min (cap-b) ((min t 15900)-(a+b))
  let e := min m.capital m.unrecaptured1250 - (a+g-t)
  ⟨a,b,c,cap-b-c,e,t-(a+cap+e)⟩

theorem trust_layers (t : Nat) (m : Mix) : form1041 t m = trustH t m := by
  have income (n q r u : Nat) : n+q-min n (r+u) = n-(u+r)+q := by omega
  have lower (t x : Nat) : min (t-x) (min t 11450) = min 11450 (t-x) := by omega
  have zero (t x : Nat) : min t 3250 - min (t-x) (min t 3250) =
      min (min x t) (min t 3250 - (t-x)) := by omega
  have rest (a m p q : Nat) :
      let b := min m p
      let c := min (m-b) q
      a+b+c+(m-b-c) = a+m := by dsimp; omega
  let x := (m.capital-(m.unrecaptured1250+m.collectiblesAnd1202))+m.qualifiedDividends
  have comm : min t (m.capital-(m.unrecaptured1250+m.collectiblesAnd1202)+m.qualifiedDividends) =
      min x t := Nat.min_comm ..
  simp only [form1041,trustH,income,lower,zero,comm,Nat.min_comm m.unrecaptured1250,
    Nat.add_comm (m.capital+m.qualifiedDividends),x]
  simp only [Nat.sub_add_eq,rest]

def compute (o : Owner) (t : Nat) (m : Mix) : Bands :=
  match o with
  | .individual f _ => scheduleD (form f t m)
  | .estate | .trust => form1041 t m

def required (o : Owner) (t : Nat) (m : Mix) : Bands :=
  match o with
  | .individual f _ => sectionH (form f t m)
  | .estate | .trust => trustH t m

theorem all_filers (o : Owner) (t : Nat) (m : Mix) : compute o t m = required o t m := by
  cases o <;> simp [compute,required,worksheet_layers,trust_layers]

def schedule : Owner → Nat → Int
  | .individual f _,t => TaxCode.Individual.C.scheduleCents f t
  | _,t => Taxable.estateCents t

def layers : Owner → Nat → Int
  | .individual f _,t => PersonalLaw.steps (TaxCode.Individual.C.sched f) t
  | _,t => CheckFederalOrdinary.fiduciary t

theorem full_rates (o : Owner) (t : Nat) : schedule o t = layers o t := by
  cases o <;> simp [schedule,layers,PersonalLaw.schedule_layers,PersonalLaw.fiduciary_layers,CheckFederalOrdinary.fiduciary]

structure Tax where
  taxableDollars : Nat
  incomeAtRate : Bands
  entireAtOrdinaryDollars : Nat
  rateScheduleCents : Nat
  taxFormDollars : Nat
  deriving Repr, DecidableEq, ToJson

def assess (o : Owner) (t : Nat) (m : Mix) : Tax :=
  let b := compute o t m
  let gain : List Int := [15*(b.at15:Int),20*(b.at20:Int),25*(b.at25:Int),28*(b.at28:Int)]
  let baseline := ordinary o t
  let capped := min (schedule o t) (schedule o b.ordinaryDollars + gain.sum)
  let worksheet := ordinary o b.ordinaryDollars + (gain.map wholeDollars).sum
  ⟨t,b,baseline.toNat,capped.toNat,(min baseline worksheet).toNat⟩

def ruleH (o : Owner) (t : Nat) (m : Mix) : Tax :=
  let p := required o t m
  let c : Int := (p.at15:Int)*15
  let d : Int := (p.at20:Int)*20
  let e : Int := (p.at25:Int)*25
  let f : Int := (p.at28:Int)*28
  let subtotal := layers o p.ordinaryDollars+c+d+e+f
  let normal := ordinaryDue o t
  let value := ordinaryDue o p.ordinaryDollars + wholeDollars c + wholeDollars d + wholeDollars e + wholeDollars f
  ⟨t,p,normal.toNat,min subtotal.toNat (layers o t).toNat,min value.toNat normal.toNat⟩

theorem smaller_amount (o : Owner) (t : Nat) (m : Mix) : assess o t m = ruleH o t m := by
  simp only [assess,ruleH,all_filers,full_rates,CheckFederalOrdinary.ordinary_exact,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.mul_comm,Int.add_assoc,Int.add_zero,Tax.mk.injEq,true_and]
  omega

theorem multiple_rates :
    compute (.individual .single false) 710000 ⟨240000,10000,14000,17000⟩ =
      ⟨460000,0,73400,145600,17000,14000⟩ ∧
    (assess .estate 4500 ⟨2000,0,0,0⟩).taxFormDollars = 438 := by decide +kernel

end TaxLaw.CheckFederalRateBands
