import TaxLaw.ProductionAndReuse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

structure Return168 where
  rule : RecoveryElection
  bonus : FirstYear168
  production : Production168 := {}
  history : MacrsEvents := {}
  basisAfter179 : Nat
  -- Each amount after §179, before bonus, calendar-year totals already
  -- excluding mid-month property and same-year dispositions.
  testedPortfolioBasis : Nat
  testedLastThreeMonths : Nat
  disposed : Option Date := none
  serviceYear : Nat := 0
  deriving Repr, ToJson, FromJson

namespace Return168
def valid (x : Return168) :=
  x.rule.asset.placed.valid && x.testedLastThreeMonths≤x.testedPortfolioBasis &&
    x.disposed.all (fun d => d.valid && d.stamp≥x.rule.asset.placed.stamp)

def sameYear (x : Return168) := x.disposed.any (fun d => d.year==x.rule.asset.placed.year)
def acceleratedQuarter (x : Return168) :=
  !x.rule.asset.midMonth && ExpenseLaw.lastThree (x.testedPortfolioBasis,x.testedLastThreeMonths)==some true

def before (x : Return168) (d : Date) :=
  if x.rule.asset.midMonth then 4*d.month-2
  else if x.acceleratedQuarter then 12*((d.month-1)/3)+6
  else 24

def term (x : Return168) (f : Bool) := x.rule.period f
def method (x : Return168) (f : Bool) :=
  let a := x.rule.asset
  if x.rule.alternative f || a.midMonth || a.kind== .treeOrVine || a.gds==300 ||
    a.qip || x.rule.electStraight then 100
  else if a.gds==180 || a.gds==240 || a.smart || x.rule.elect150 then 150 else 200

def offset (x : Return168) (j : Nat) := 48*j-x.before x.rule.asset.placed
def last (x : Return168) (f : Bool) :=
  match x.disposed with
  | none => x.term f
  | some d => min (x.term f)
      (48*(d.year-x.rule.asset.placed.year)+x.before d-x.before x.rule.asset.placed)

def switches (x : Return168) (f : Bool) (i : Nat) :=
  x.method f==100 || x.method f * (x.term f - x.offset i)<100*x.term f

/-- Compute from opening balance using the larger allowance. After the
    first switch the remaining term continues to fall. Round to dollars. -/
def step (x : Return168) (f : Bool) (j basis : Nat) : Nat :=
  let active := min (x.last f) (x.offset (j+1)) - x.offset j
  let sl := x.switches f j
  let den := if sl then x.term f-x.offset j else 100*x.term f
  let mul := if sl then 1 else x.method f
  min basis ((basis*active*mul+den/2)/den)

def opening (x : Return168) (f : Bool) (basis : Nat) : Nat → Nat
  | 0 => basis
  | j+1 =>
    let n := x.opening f basis j
    n-x.step f j n

def portion (x : Return168) (f : Bool) : Nat :=
  let covered := x.rule.part103 x.basisAfter179
  if f then covered else x.basisAfter179-covered

def extra (x : Return168) (f : Bool) : Nat :=
  if !x.valid || x.sameYear then 0
  else x.production.additional x.rule x.bonus f (x.portion f)

def regular (x : Return168) (f : Bool) : Nat :=
  if !x.valid || !x.rule.applies || x.sameYear || x.offset x.serviceYear≥x.last f ||
      x.bonus.subject != .tangible || (x.bonus.plantElection && x.bonus.plant x.rule) then 0
  else x.step f x.serviceYear (x.opening f (x.portion f-x.extra f) x.serviceYear)

def total (x : Return168) : Nat :=
  x.regular false+x.regular true+(if x.serviceYear=0 then x.extra false+x.extra true else 0)

def methodLines (x : Return168) (f : Bool) : List EstimateLine :=
  let r := x.rule
  let a := r.asset
  let ok := x.valid && r.applies && !x.sameYear
  let t := fun (v : Bool) => metTest (ok && v)
  let meth := x.method f
  let selected := fun v => rateAtRow (ok && meth==v) v 100
  let months := rateAtRow ok (x.term f) 4
  let placedAt := rateAtRow ok (x.before a.placed) 4
  let mq := x.acceleratedQuarter
  let mm := a.midMonth
  let hy := !mm && !mq
  [baseLine x.valid x.total,rateAtRow ok meth 100,months,placedAt,metTest ok,
   selected 200,selected 200,baseLine (ok && x.switches f x.serviceYear) (x.regular f),
   selected 150,t (meth==150 && (a.gds==180 || a.gds==240)),t (meth==150 && a.smart),
   t (meth==150 && r.elect150),selected 100,t (a.gds==468),t a.residential,t (a.gds==600),
   t r.electStraight,t (a.kind== .treeOrVine),t (a.gds==300),t a.qip,baseLine ok 0,
   taxLine (ok && (r.electStraight || r.elect150)) "Irrevocable service-year class election.",
   numbers ok a.gds,placedAt,t hy,t mm,t (a.gds==468),t a.residential,t (a.gds==600),
   rateAtRow (ok && mm) (x.before a.placed) 4,t mq,baseLine ok x.testedLastThreeMonths,
   fractionLine ok (2*x.testedPortfolioBasis) 5,t mq,metTest (mm || x.sameYear),metTest mm,
   metTest x.sameYear,numbers (ok && hy) 6,rateAtRow (ok && mm) (x.before a.placed) 4,
   rateAtRow (ok && mq) (x.before a.placed) 4]

end Return168

/-- (a) reports the combined dollar result. For a partially bond-financed
    asset, individual component rows illustrate the unfinanced portion.
    Subsection (g) reports the financed portion and its ADS floor. -/
def rows168 (x : Return168) : List EstimateLine :=
  let r := x.rule
  let f := x.portion true>0 && x.portion false==0
  let cost := if x.sameYear then 0 else x.portion f
  x.methodLines f ++ r.asset.classification ++ r.systemLines x.basisAfter179 ++
    statutoryEquipment r.asset ++ propertyAndTransfer r x.history x.basisAfter179 ++
    statutoryStructures r.asset ++ r.reservationLines f ++
    x.bonus.clausesK r f (cost-x.production.factoryAmount r x.bonus f cost) ++
    x.production.lines r x.bonus f cost

def seventhYearMachine (d : Nat) : Return168 :=
  {rule:=machineService 2026,bonus:=januaryContract d,basisAfter179:=70000,
   testedPortfolioBasis:=200000,testedLastThreeMonths:=80000}

theorem macrs_before_and_after_cutoff :
    (seventhYearMachine 19).total=22000 ∧ (seventhYearMachine 20).total=70000 ∧
    ({seventhYearMachine 19 with testedLastThreeMonths:=80001} : Return168).total=24000 ∧
    ({seventhYearMachine 20 with serviceYear:=1} : Return168).total=0 := by decide +kernel

theorem annual_basis_rolls (x : Return168) (financed : Bool) (b year : Nat) :
    x.opening financed b year = x.opening financed b (year+1) +
      x.step financed year (x.opening financed b year) := by
  rw [Return168.opening]
  have h : x.step financed year (x.opening financed b year) ≤ x.opening financed b year :=
    Nat.min_le_left _ _
  omega

set_option maxRecDepth 32000 in
theorem cost_recovery_rows (x : Return168) : (rows168 x).length=557 := rfl

end TaxLaw.IncomeDeductionsLaw
