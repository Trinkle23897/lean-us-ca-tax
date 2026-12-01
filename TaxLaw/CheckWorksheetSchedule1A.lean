import TaxLaw.CheckFederalPay

namespace TaxLaw.CheckWorksheetSchedule1A
open CheckFederalSenior (Adult Profile Income married joint close spouseClose modified)
open CheckFederalPay (Category Facts Amount)

/-- Count a person's own amount. Only line 36 has an age test. -/
def personal (senior : Bool) (a : Adult) (d : California.Date) (amount : Nat) :=
  if a.numberOnReturn = .tin ∨ a.numberOnReturn = .absent ∨
     (senior ∧ (California.Statute.tomorrow d).stamp < a.birthday65.stamp)
    then 0 else amount

def onReturn (p : Profile) (senior : Bool) (first second : Nat) :=
  let own := personal senior p.taxpayer (close p) first
  if p.filing = .mfj then
    (p.spouse.map fun s => personal senior s.adult (spouseClose p) second).getD 0 + own
  else if married p then 0 else own

private theorem byPerson (flag : Bool) (a : Adult) (d : California.Date) (v : Nat) :
    personal flag a d v =
      if (if flag then CheckFederalSenior.qualifies a d else a.numberOnReturn.workNumber)
        then v else 0 := by
  cases flag <;> cases h : a.numberOnReturn <;>
    simp [personal,h,CheckFederalSenior.qualifies,CheckFederalSenior.aged,
      CheckFederalSenior.NumberOnReturn.workNumber] <;> grind

private theorem people (p : Profile) : CheckFederalSenior.numberQualified p = onReturn p true 1 1 := by
  cases h : p.spouse <;> simp [CheckFederalSenior.numberQualified,onReturn,h,byPerson,joint] <;> grind

/-- Line 35, computed backwards from the zero point. Unit is 1/100 cent. -/
def line35 (j : Bool) (magi : Int) : Nat :=
  6 * min 10000000 ((if j then 25000000 else 17500000) - magi).toNat

theorem seniorEnd (j : Bool) (m : Int) :
    line35 j m = 0 ↔ m ≥ (if j then 25000000 else 17500000) := by
  cases j <;> simp [line35] <;> omega

theorem seniorSlope (j : Bool) (m : Int) (over : m ≥ if j then 15000000 else 7500000)
    (positive : line35 j m > 0) : line35 j (m+1) + 6 = line35 j m := by
  cases j <;> simp [line35] at * <;> omega

theorem section151 (p : Profile) (i : Income) (ok : CheckFederalSenior.profileOK p = true) :
    ∃ a : CheckFederalSenior.Amount, CheckFederalSenior.exemptions.run (.individual p i) = .ordinary a ∧
      a.ordinaryExemptionCents = 0 ∧ a.qualifyingSeniors = onReturn p true 1 1 ∧
      a.enhancedHundredthsOfCent = onReturn p true 1 1 * line35 (joint p) (modified i) := by
  have per : CheckFederalSenior.eachHundredths p i = line35 (joint p) (modified i) := by
    cases h : joint p <;> simp [CheckFederalSenior.eachHundredths,line35,h] <;> omega
  refine ⟨CheckFederalSenior.compute p i, ?_, rfl, people p, ?_⟩
  · change CheckFederalSenior.run (.individual p i) = .ordinary (CheckFederalSenior.compute p i)
    simp [CheckFederalSenior.run,ok]
  · simp [CheckFederalSenior.compute,people,per,Nat.mul_comm]

def payStart (j : Bool) : Int := if j then 30000000 else 15000000

/-- Lines 7/15. Prequalified amounts from each worker, in twelfths of a cent. -/
def base (x : Facts) (c : Category) :=
  let cap := if c = .overtime ∧ x.persons.filing ≠ .mfj then 12500 else 25000
  min (1200*cap) (onReturn x.persons false
    (CheckFederalPay.receipts x.payroll c) (CheckFederalPay.receipts x.spousePayroll c))

/-- Lines 11–13/19–21. Work in signed cents until the last line. -/
def pay (j : Bool) (m : Int) (b : Nat) : Nat :=
  if m ≤ payStart j then b
  else ((b : Int) - 120000 * ((m - payStart j) / 100000)).toNat

theorem payBand (j : Bool) (m : Int) (b k : Nat)
    (lo : payStart j + 100000*k ≤ m) (hi : m < payStart j + 100000*(k+1)) :
    pay j m b = b - 120000*k := by
  unfold pay
  split <;> omega

theorem payEnd (j : Bool) (m : Int) (b : Nat) :
    pay j m b = 0 ↔ b = 0 ∨ m ≥ payStart j + 100000 * (((b : Int)+119999)/120000) := by
  unfold pay
  split <;> omega

private theorem earnings (x : Facts) (c : Category) :
    CheckFederalPay.reported x c = onReturn x.persons false
      (CheckFederalPay.receipts x.payroll c) (CheckFederalPay.receipts x.spousePayroll c) := by
  cases h : x.persons.spouse <;> simp [CheckFederalPay.reported,onReturn,h,byPerson,joint] <;> grind

theorem line13or21 (x : Facts) (c : Category) :
    CheckFederalPay.allowance x c = pay (joint x.persons) (modified x.income) (base x c) := by
  unfold CheckFederalPay.allowance CheckFederalPay.reduction base pay payStart
  rw [earnings]
  by_cases j : x.persons.filing = .mfj <;> by_cases o : c = .overtime <;>
    simp [joint,j,o] <;> split <;> omega

/-- Compare the two SSTB treatments before converting to cents. -/
def worksheet (tips : Bool) (x : Facts) (m : Int) : Amount :=
  let value := fun c => pay (joint x.persons) m (base x c)
  let n := value (if tips then .tips2025 else .overtime)
  ⟨value (if tips then .tipsStrict else .overtime), n,
    n/12 + if n%12 < 6 then 0 else 1⟩

theorem sections224and225 (tips : Bool) (x : Facts) (ok : CheckFederalPay.dataOK tips x = true) :
    (if tips then CheckFederalPay.tips.run x else CheckFederalPay.overtime.run x) =
      if x.persons.filing = .mfj ∨ married x.persons = false
        then .ordinary (worksheet tips x (modified x.income)) else .outside := by
  have rounding (n : Nat) : (n+6)/12 = n/12 + if n%12 < 6 then 0 else 1 := by split <;> omega
  have go : CheckFederalPay.run tips x =
      if x.persons.filing = .mfj ∨ married x.persons = false
        then .ordinary (worksheet tips x (modified x.income)) else .outside := by
    simp only [CheckFederalPay.run,CheckFederalPay.resolve,line13or21,rounding,worksheet,ok]
    simp [joint]
    grind
  cases tips <;> exact go

theorem magiGap (i : Income) (line45 line44 line50 : Nat) :
    modified (i.from2555 line45 line44) - CheckFederalSenior.scheduleMagi i line45 line50 =
      (line44 : Int) - line50 := by
  simp [modified,CheckFederalSenior.scheduleMagi,Income.from2555,CheckFederalSenior.agi]
  omega

/-- Both are born January 1, 1961. The domestic FLSA premium and
    the spouse's tips are separate from the §911 exclusion. -/
def family (agi : Int) : Facts :=
  let i : Income := ⟨agi,0,0,0,0⟩
  let tip := { CheckFederalTips.cafe with paidCents := 2600000, requiredOrDistributedCents := 0 }
  ⟨CheckFederalSenior.couple,i.from2555 4000000 100000,
    ⟨[],[⟨.furnishedW2,.statement .requiredPremium 1500000⟩]⟩,⟨[⟨[tip],none,false⟩],[]⟩⟩

def actual (x : Facts) : Option (Nat × Nat × Nat) :=
  match CheckFederalSenior.run (.individual x.persons x.income), CheckFederalPay.run true x, CheckFederalPay.run false x with
  | .ordinary a, .ordinary b, .ordinary c => some (a.enhancedHundredthsOfCent,b.roundedCents,c.roundedCents)
  | _, _, _ => none

def form (x : Facts) (line45 line50 : Nat) : Nat × Nat × Nat :=
  let m := CheckFederalSenior.scheduleMagi x.income line45 line50
  (onReturn x.persons true 1 1 * line35 (joint x.persons) m,
    (worksheet true x m).roundedCents, (worksheet false x m).roundedCents)

theorem household :
    actual (family 16000000) = some (58800000,2500000,1500000) ∧
    form (family 16000000) 4000000 0 = (60000000,2500000,1500000) ∧
    actual (family 25999999) = some (0,2500000,1500000) ∧
    actual (family 26000000) = some (0,2490000,1490000) ∧
    form (family 26000000) 4000000 0 = (0,2500000,1500000) := by decide +kernel

theorem oneNumber :
    let x := family 16000000
    let a := {x.persons.taxpayer with numberOnReturn := .tin}
    actual {x with persons := {x.persons with taxpayer := a}} = some (29400000,2500000,0) ∧
    actual {x with persons := {x.persons with spouse := some ⟨a,.hasGross,false⟩}} =
      some (29400000,0,1500000) := by decide +kernel

theorem missedBirthday :
    let x := family 16000000
    let a := {x.persons.taxpayer with birthday65 := ⟨2026,1,2⟩}
    actual {x with persons := {x.persons with taxpayer := a}} = some (29400000,2500000,1500000) ∧
    actual {x with persons := {x.persons with taxpayerDeath := some ⟨2025,12,30⟩}} =
      some (29400000,2500000,1500000) := by decide +kernel

/-- Carry all three deductions into one standard-deduction return. -/
theorem taxableIncome :
    let x := family 16000000
    let r : CheckFederalStandard.Return :=
      ⟨x.persons,x.income,16000000,false,.doesNotQualify,.doesNotQualify,
        false,false,none,⟨0,0,0,0,0,0⟩⟩
    CheckFederalPay.complete r x.payroll x.spousePayroll =
      .ordinary (.individual ⟨false,false,3470000,0,58800000,0,794200000,false⟩) := by decide +kernel

end TaxLaw.CheckWorksheetSchedule1A
