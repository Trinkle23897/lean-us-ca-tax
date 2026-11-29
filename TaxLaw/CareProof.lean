import TaxLaw.CareOrdering
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual California Personal
theorem program_effect (x : CareFile) (r : CareOutcome) (h : taxCare x = .ok r) :
    setupOK x ∧ assisted x = .ok r.benefits ∧
    r.serviceAmountsUS.sum = r.federalSchedule.expenses+r.benefits.excluded ∧
    r.benefits.excluded+r.benefits.taxable = r.benefits.grossValue ∧
    r.owner.federal.line.cdcc =
      D.used (r.owner.federal.line.taxBeforeCredits-r.owner.federal.audit.regularFTC) r.usRequested ∧
    r.owner.netTax = r.owner.federal.line.netTax+r.owner.california.netTax := by
  unfold taxCare at h
  split at h <;> try contradiction
  rename_i good
  cases k : assisted x <;> simp only [k,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i a
  cases w : prepare (withAssistance x a) <;> simp only [w] at h <;> try contradiction
  rename_i p
  cases v : checkOutput (withAssistance x a) (stateSheet x a p) (resultCare x a p).owner <;>
    simp only [v] at h <;> try contradiction
  rw [←Except.ok.inj h]
  have b := no_duplicate_cost x a k false
  have u := both_elections (status x) (careFigures false x a) (withAssistance x a) (stateSheet x a p)
  exact ⟨by grind,rfl,b.1.symm,b.2,u.2,u.1⟩

theorem care_reaches_limit (x : CareFile) (r : CareOutcome) (ok : taxCare x = .ok r) :
    0 ≤ r.owner.federal.line.cdcc ∧ r.owner.federal.line.cdcc ≤ max 0 r.usRequested ∧
    (r.owner.federal.line.taxBeforeCredits ≤ r.owner.federal.audit.regularFTC →
       r.owner.federal.line.cdcc = 0) := by
  rw [(program_effect x r ok).2.2.2.2.1]
  simp only [D.used,D.pos]; omega

-- §129(a)(2)(B) assigns an excess over this statutory dollar cap
-- to the service year, independently of the year of payment.
def capExcessByYear (year services paid total : Nat) (f : Filing) :=
  if services ≤ paid && year == services then total-assistanceCap services f else 0

theorem no_shift_to_payment (services paid total : Nat) (f : Filing) (later : paid > services) :
    capExcessByYear services services paid total f = total-assistanceCap services f ∧
    capExcessByYear paid services paid total f = 0 := by
  simp [capExcessByYear]; grind

-- Inputs use IRC §32(c)(2) earnings stripped of all assistance for
-- the purposes of §129, even the taxable portion. Section 21
-- separately includes any taxable dependent-care benefits.
theorem wage_ceiling (x : CareFile) (a : Payment) (e : Employee) :
    let c := award x a e
    let w := earnings (status x) (persons false x) x.yearInOrder
    c.excluded ≤ w.1 ∧ c.excluded ≤ assistanceCap 2025 (status x) ∧
      (status x = .mfs ∨ status x = .mfj → c.excluded ≤ w.2) ∧
    (careFigures false x c).ownEarnings = w.1+c.taxable := by
  refine ⟨?_,?_,?_,rfl⟩
  all_goals
    simp only [award,PersonalCredit.excludable,(benefit_years _).1]
    grind

theorem state_before_liability (s : California.Care) (f : Filing) (a : Int)
    (n : a ≤ 100000) :
    let lim := min (limitCare true 2025 s.persons s.excludedBenefits) s.expenses
    let receipts := min s.ownEarnings (if f == .mfj then s.jointSpouseEarnings else s.ownEarnings)
    careCredit s f a = percent (percent (min lim receipts : Nat) (pctUS 2025 (f == .mfj) a))
      (pctState 2025 a) + s.priorYearCredit := by
  simp [careCredit,pctState,pctUS,limitCare,D.cdccPercent2025,D.ceilDiv,D.pos,pos,
    show ¬ a > 100000 by omega,Nat.min_comm]
  rw [show max 0 (a-15000)+2000-1 = max 0 (a-15000)+1999 by omega]

def sampleChild : Recipient :=
  ⟨⟨2012,6,1⟩,false,true,true,true,true,false,none,none,true⟩

def supplier (day : Date) : Service :=
  ⟨0,day,true,2200,true,true,8,false,false,none,12,true,true,⟨true,true,false,false⟩⟩

def houseIncome (salary : Nat) : Input :=
  let h : Household := {California.Examples.worker with
      filing := .hoh, dependents := [{age := 13}], wages := salary}
  {Cases.baseline with base := {Cases.baseline.base with household := h}}

def singleHistory : CareFile :=
  ⟨houseIncome 66000,⟨false,false,false,false,0,0,false⟩,[sampleChild],
    [supplier ⟨2025,5,31⟩,supplier ⟨2025,6,1⟩],
    List.replicate 12 ⟨⟨5500,false,false⟩,⟨0,false,false⟩,false⟩,none,none,none,true,true,true,true⟩

def inspectSupplier (due : Bool) :=
  let v := supplier ⟨2025,5,31⟩
  {singleHistory with entries := [{v with identity := ⟨true,false,false,due⟩}]}

def oldCare : CareFile :=
  let old : Arrears := ⟨true,1,1800,2000,300,72000,1800,72000⟩
  {singleHistory with paidLateUS := some old, paidLateState := some old}

def collegeWife (enrolledMonths : Nat) : CareFile :=
  let h : Household := {California.Examples.worker with
       filing := .mfj, spouse := some {age := 34},dependents := [{age := 4},{age := 8}],wages := 66000}
  let xs : List Period := (List.range 12).map (fun m =>
    ⟨⟨5500,false,false⟩,⟨0,m<enrolledMonths,false⟩,false⟩)
  {singleHistory with
    before := {Cases.baseline with base := {Cases.baseline.base with household := h}},
    marital := ⟨true,false,false,true,8000,12000,false⟩,
    people := [{sampleChild with born := ⟨2021,2,2⟩},{sampleChild with born := ⟨2017,5,31⟩}],
    entries := [{supplier ⟨2025,3,4⟩ with paid := 6000}], yearInOrder := xs}

def planEarnings (above : Bool) (pay : Nat) : Employee :=
  ⟨0,if above then 175000 else 66000,above,0,pay,pay,true,false,66000⟩
def workerBenefit (dollarShort : Bool) :=
  let p : Program :=
    ⟨true,true,true,true,true,false,false,false,false,
     [planEarnings true 5000,planEarnings false (if dollarShort then 2749 else 2750)],true⟩
  {collegeWife 12 with employeeAssistance := some ⟨p,0,5000⟩}

def separated (pays : Nat) : CareFile :=
  let b := (houseIncome 54000).base
  let status := {b with
     federalItemize := some false,californiaItemize := some false,household := {b.household with filing := .mfs}}
  {singleHistory with
    before := {singleHistory.before with base := status},
    yearInOrder := List.replicate 12 ⟨⟨4500,false,false⟩,⟨6500,false,false⟩,false⟩,
    marital := ⟨true,false,true,true,pays,20000,true⟩}

def unableSpouse (hours : Nat) : CareFile :=
  let x := collegeWife 0
  let h := {x.before.base.household with dependents := []}
  {x with
    before := {x.before with base := {x.before.base with household := h}},
    yearInOrder := List.replicate 12 ⟨⟨5500,false,false⟩,⟨0,false,true⟩,false⟩,
    people := [⟨⟨1991,5,22⟩,true,false,false,true,true,true,none,none,true⟩],
    entries := [{supplier ⟨2025,5,1⟩ with regularHoursClientInHomeEachDay := hours,paid := 4000}]}
end TaxLaw.JointCondition
