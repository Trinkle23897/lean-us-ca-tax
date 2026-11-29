import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Remuneration
open SourceReading Lean

/-- Entries mark the first day rights can be transferred free of the
    forfeiture risk, or the first day that risk lapses. Each must
    account for §83(c)(3). Values ignore lapsing restrictions. -/
structure Grant where
  transfer : Option ISO.Vest
  pricePaid : Nat
  transferable : Option ISO.Vest
  riskEnds : Option ISO.Vest
  filed : Option Date
  holidays : List Date
  actualEmployeePropertyNoExclusionDeferralOrPriorSale : Bool
  deriving Repr, ToJson, FromJson

def earlier : Option ISO.Vest → Option ISO.Vest → Option ISO.Vest
  | none,b => b
  | a,none => a
  | some a,some b => if a.day.stamp ≤ b.day.stamp then some a else some b

def consistent (a b : ISO.Vest) := a.day != b.day || a.fmv == b.fmv

def complete (x : Grant) : Bool :=
  match x.transfer with
  | none => x.filed.isNone && x.transferable.isNone && x.riskEnds.isNone && x.pricePaid == 0
  | some t =>
    let coherent := fun v : ISO.Vest =>
      v.day.valid && v.day.stamp ≥ t.day.stamp && consistent t v
    x.actualEmployeePropertyNoExclusionDeferralOrPriorSale && t.day.valid && t.day.year ≤ 2025 &&
      x.transferable.all coherent && x.riskEnds.all coherent &&
      x.transferable.all (fun a => x.riskEnds.all (consistent a)) &&
      x.filed.all (fun d => ISO.timely83b t.day d x.holidays)

structure Stock where
  measured : Option Date
  wageThisYear : Nat
  /-- Includes prior recognized compensation. None for a mere promise. -/
  basisAtYearEnd : Option Nat
  /-- Matching service-recipient amount before separate §162 limits. -/
  amountForServiceRecipient : Nat
  usedElection : Bool
  deriving Repr, DecidableEq, ToJson

def value (x : Grant) (elect : Bool) : Stock :=
  let event := if elect then x.transfer else earlier x.transferable x.riskEnds
  let known := event.filter (fun v => v.day.year ≤ 2025)
  let gain := (known.map (fun v => v.fmv - x.pricePaid)).getD 0
  let current := if known.any (fun v => v.day.year == 2025) then gain else 0
  ⟨known.map ISO.Vest.day,current,x.transfer.map (fun _ => x.pricePaid+gain),current,elect⟩

def stock (x : Grant) := value x x.filed.isSome

def employeeTransfer : Article "US:83" :=
  ⟨checked (fun x => complete x && x.transfer.isSome) (fun x => x.filed.isSome)
    (fun x => value x false) (fun x => value x true) stock
    (by intro x _; unfold stock; cases x.filed.isSome <;> rfl)⟩

/-- Reg. §1.83-2(a). Previously taxed compensation is not recoverable.
    If substantially nonvested capital stock is forfeited, its cost
    less proceeds can still give a capital loss. -/
def afterForfeiture (paid received : Nat) : Nat × Nat := (0,paid-received)

def cancelRestriction (noncompensatoryProven matchingNonDeductionProven : Bool)
    (fmvAfter fmvBefore cancellationCost : Nat) :=
  if noncompensatoryProven && matchingNonDeductionProven then 0
  else fmvAfter-(fmvBefore+cancellationCost)

theorem first_trigger (x : Grant) (a b : ISO.Vest) (h : x.filed = none)
    (u : x.transferable = some a) (r : x.riskEnds = some b)
    (sooner : a.day.stamp ≤ b.day.stamp) (y : a.day.year = 2025) :
    (stock x).measured = some a.day ∧ (stock x).wageThisYear = a.fmv - x.pricePaid := by
  simp [stock,value,Option.filter,h,earlier,u,r,sooner,y]

theorem no_second_wage (x : Grant) (d : Date) (t : ISO.Vest)
    (f : x.filed = some d) (received : x.transfer = some t) (past : t.day.year < 2025) :
    (stock x).wageThisYear = 0 ∧ (stock x).basisAtYearEnd = some (max x.pricePaid t.fmv) := by
  simp [stock,value,Option.filter,f,received,Nat.le_of_lt past,Nat.ne_of_lt past]; omega

theorem loss_not_income (paid received : Nat) :
    (afterForfeiture paid received).1 = 0 ∧ (afterForfeiture paid received).2 ≤ paid := by
  simp [afterForfeiture]

theorem cancelled :
    cancelRestriction true false 120000 40000 9000 = 71000 ∧
    cancelRestriction true true 120000 40000 9000 = 0 := by decide +kernel

/-- RTC §17502. Totals include all classes in grant order. -/
structure StateOption where
  designatedAtGrantEmployeeOfIssuer : Bool
  grant : Date
  exercised : Date
  lastDay : Date
  permanentlyDisabled : Bool
  issuerEarnings : Nat
  cumulativeShares : Nat
  grantValues : Nat
  elected83b : Bool

def qualifies (x : StateOption) : Bool :=
  x.designatedAtGrantEmployeeOfIssuer && x.grant.valid && x.exercised.valid && x.lastDay.valid &&
  1997 ≤ x.grant.year && x.grant.year < 2002 && x.grant.stamp ≤ x.exercised.stamp &&
  (x.exercised.stamp ≤ x.lastDay.stamp ||
    ISO.within x.lastDay (if x.permanentlyDisabled then 12 else 3) x.exercised) &&
  x.issuerEarnings ≤ 40000 && x.cumulativeShares ≤ 1000 && x.grantValues < 100000

def qualifiedStateOption : Article "CA:17502" :=
  ⟨checked qualifies StateOption.elected83b (fun _ => true) (fun _ => false)
    (fun x => !x.elected83b) (by intro x _; cases x.elected83b <;> rfl)⟩

theorem dollar_boundary :
    let q := StateOption.mk true ⟨2001,12,31⟩ ⟨2003,1,5⟩ ⟨2003,2,4⟩ false 40000 1000 99999 false
    qualifies q ∧ qualifies {q with grantValues := 100000} = false ∧
    qualifies {q with issuerEarnings := 40001} = false := by decide +kernel

end TaxLaw.Remuneration
