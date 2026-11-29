import TaxLaw.UnemploymentBase
namespace TaxLaw.Payroll
open Lean TaxCode.Individual

-- One record per ordinary unrelated private employer, with identical
-- income, OASDI (before cap), HI, SDI and pre-cap unemployment wages.
-- Artificial IDs, not EINs. FUTA liable, all state UI paid on time.
structure Pay where
  id : Nat
  gross : Nat
  faceFederal : Nat
  faceCalifornia : Nat
  ssHeldAboveAnnualLimitCents : Nat
  uiRateBP : Nat
  subjectETT : Bool
  deriving Repr, ToJson, FromJson
def Pay.ss (x : Pay) := tax (min 176100 x.gross) 620
def Pay.hi (x : Pay) := tax x.gross 145
def Pay.extra (x : Pay) := Wages.cumulativeWithholding x.gross
def Pay.sdi (x : Pay) := tax x.gross 120
def Pay.held (x : Pay) :=
  100*(x.faceFederal+x.faceCalifornia) + x.ss + x.hi + x.extra + x.sdi + x.ssHeldAboveAnnualLimitCents
def Pay.fund (x : Pay) := paidCA x.gross x.uiRateBP
def Pay.ett (x : Pay) := if x.subjectETT then tax (min 7000 x.gross) 10 else 0
def Pay.valid (x : Pay) :=
  x.id > 0 && x.gross > 0 && (x.ssHeldAboveAnnualLimitCents == 0 || x.gross ≥ 176100) &&
  x.uiRateBP ≥ 150 && x.uiRateBP ≤ 620 && x.uiRateBP%10 == 0 && x.held ≤ 100*x.gross
def validWorker (xs : List Pay) :=
  decide (xs.map Pay.id).Nodup && xs.all Pay.valid
def base (xs : List Pay) : Wages.W2 :=
  let sum := (xs.map Pay.gross).sum
  ⟨min 176100 sum, sum⟩
def returnSS (xs : List Pay) := recover (xs.map fun p => p.ss+p.ssHeldAboveAnnualLimitCents)
def wages (id gross f c : Nat) : Pay := ⟨id,gross,f,c,0,340,true⟩

structure Jobs where
  first : List Pay
  joint : Option (List Pay)
  paidEligibleResidentialProperty : Nat
  matchedOrdinaryBasesIndependentEmployersAllLeviesDueAnnualRoundingNoOtherItems : Bool
  deriving Repr, ToJson, FromJson
structure CashFlow where
  owner : Personal.Output
  first : SSOver
  second : SSOver
  regularMedicareCents : Nat
  extraMedicareCollectedCents : Nat
  sdiCents : Nat
  incomeWithheldUS : Nat
  incomeWithheldCA : Nat
  employerBasicCents : Nat
  employerFederalUnemploymentCents : Nat
  employerUICents : Nat
  employerETTCents : Nat
  fill8959 : Bool
  usBalanceCents : Int
  caBalanceCents : Int
  totalEmployeeCents : Int
  deriving Repr, ToJson

def cash (t : Personal.Output) (xs ys : List Pay) (limit : Nat) : CashFlow :=
  let both := xs++ys
  let a := returnSS xs
  let b := returnSS ys
  let hi := (both.map Pay.hi).sum
  let extra := (both.map Pay.extra).sum
  let state := (both.map Pay.sdi).sum
  let fedHeld := (both.map Pay.faceFederal).sum
  let caHeld := (both.map Pay.faceCalifornia).sum
  let dueUS := 100*t.federal.line.netTax-100*fedHeld-extra-a.specialCreditCents-b.specialCreditCents
  let dueCA := 100*t.california.netTax-100*caHeld
  let total := 100*(t.federal.line.netTax+t.california.netTax)+a.regularEmployeeCents+b.regularEmployeeCents+hi+state
  ⟨t,a,b,hi,extra,state,fedHeld,caHeld,hi+(both.map Pay.ss).sum,
   (both.map fun p => (credit p.fund).netCents).sum,
   (both.map fun p => p.fund.contributedTimelyCents).sum,(both.map Pay.ett).sum,
   (both.map Pay.gross).sum > limit || both.any (·.gross > 200000),dueUS,dueCA,total⟩
theorem paycheck_balances (t : Personal.Output) (x y : List Pay) (limit : Nat) :
    let r := cash t x y limit
    r.usBalanceCents+r.caBalanceCents+
      (r.incomeWithheldUS+r.incomeWithheldCA)*100+r.extraMedicareCollectedCents+
        r.first.specialCreditCents+r.second.specialCreditCents =
    100*(t.federal.line.netTax+t.california.netTax) := by simp only [cash]; omega
def jointReturn (x : Jobs) : Except String CashFlow := do
  let a := x.first
  let b := x.joint.getD []
  let both := a++b
  let earners := Wages.Earners.mk (base a) (base b)
  let w := Wages.medicare earners
  if !x.matchedOrdinaryBasesIndependentEmployersAllLeviesDueAnnualRoundingNoOtherItems ||
      w < 35000 || !validWorker a || !validWorker b ||
      a.any (fun p => b.any (fun q => p.id == q.id && (p.uiRateBP != q.uiRateBP || p.subjectETT != q.subjectETT))) then
    throw "One annual ordinary W-2 per unrelated CA employer per person. Reconcile distinct pay, bases, withholding, UI and ETT. Ages 35, no dependents, income election for SALT, no other items."
  let f := if x.joint.isSome then Filing.mfj else .single
  let h : Household := {filing := f, head := ⟨35,false⟩,spouse := x.joint.map (fun _ => ⟨35,false⟩),
                        wages := w, wagesSpouse := earners.spouse.medicare}
  let sal : SALT.Ledger :=
    ⟨true,(both.map Pay.faceCalifornia).sum,[],dollars (both.map Pay.sdi).sum,0,none,
      .income,x.paidEligibleResidentialProperty,0,none,0⟩
  let q : Personal.Input := {base := {Cases.baseline.base with household := h},
                             localTaxes? := some sal, wageBases := some earners}
  return cash (← Personal.calculate q) a b (A.amtThreshold f).toNat

def monowage (joint : Bool) (bad := 0) : Jobs :=
  ⟨[{wages 1 240000 34000 17000 with ssHeldAboveAnnualLimitCents := bad}],
     if joint then some [] else none,14000,true⟩
def dualWage (joint separatePerson : Bool) : Jobs :=
  let p := wages 1 120000 17000 8500
  let q := wages 2 120000 17000 8500
  if separatePerson then ⟨[p],some [q],14000,true⟩
  else ⟨[p,q], if joint then some [] else none,14000,true⟩
set_option maxRecDepth 100000 in
theorem credit_per_person :
    (jointReturn (dualWage true false)).toOption.map (·.first.specialCreditCents) = some 396180 ∧
    (jointReturn (dualWage true true)).toOption.map
      (fun x => x.first.specialCreditCents+x.second.specialCreditCents) = some 0 := by decide +kernel
end TaxLaw.Payroll
