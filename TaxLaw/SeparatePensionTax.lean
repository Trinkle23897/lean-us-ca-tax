import TaxLaw.DistributionInParts
namespace TaxLaw.RetirementLaw
open Lean
structure DistributionTax where
  parts : TaxParts
  regularPension : Nat
  capitalTax : Nat
  worksheet : Option Average
  separateTax : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def forOne (p : OneRecipient) (a : TaxParts) : OrdinarySum :=
  ⟨a.ordinaryBeforeEstate,p.boxes.actuarial,a.ordinaryEstate,1,1⟩

def partII (ca : Bool) (n : Nat) :=
  if ca then (11*n+100)/200 else (n+2)/5

theorem capital_rate (ca : Bool) (n v : Nat) :
    some (partII ca n) = some v ↔
      let x := n * (if ca then 55 else 200)
      1000*v ≤ x+500 ∧ x < 1000*v+500 := by
  cases ca <;> simp [partII] <;> omega

def classifyParts (ca : Bool) (p : OneRecipient) (a : TaxParts) : Option DistributionTax :=
  let c := partII ca a.capitalBase
  if averaging p.election then
    (average ca (forOne p a)).map (fun w => ⟨a,0,c,some w,c+w.ordinaryTax⟩)
  else some ⟨a,a.ordinaryBeforeEstate,c,none,c⟩

def distributionTax (ca : Bool) (p : OneRecipient) :=
  (splitIncome ca p).bind (classifyParts ca p)

def TaxOnParts (ca : Bool) (p : OneRecipient) (v : DistributionTax) :=
  AccountedFor ca p v.parts ∧ v.capitalTax = partII ca v.parts.capitalBase ∧
    ((averaging p.election ∧ v.regularPension = 0 ∧ ∃ w, Line29 ca (forOne p v.parts) w ∧
        v.worksheet = some w ∧ v.separateTax = v.capitalTax + w.ordinaryTax) ∨
     (¬averaging p.election ∧ v.worksheet = none ∧ v.regularPension = v.parts.ordinaryBeforeEstate ∧
        v.separateTax = v.capitalTax))

theorem one_receipt_two_routes (ca : Bool) (p : OneRecipient) (v : DistributionTax) :
    distributionTax ca p = some v ↔ TaxOnParts ca p v := by
  simp only [distributionTax,Option.bind_eq_some_iff,classifyParts,TaxOnParts,←income_counted_once,
    ←subtract_annuity_before_sharing]
  cases v
  cases averaging p.election <;> simp [Option.map_eq_some_iff] <;> grind

structure DistributionPair where
  payment : SpecialPayment
  us : OneRecipient
  state : OneRecipient
  boxesConfirmedSameParticipantSoleRecipient : Bool
  separateCaliforniaChoiceAuthorizedAndTimely : Bool
  deriving Repr, ToJson, FromJson

def checkedPair (q : DistributionPair) :=
  let d := q.payment.event
  let death := q.us.dateOfDeath
  q.boxesConfirmedSameParticipantSoleRecipient &&
   (d.cause.onDeath == death.isSome) && death == q.state.dateOfDeath &&
   death.all (fun t => d.cause.birth.stamp ≤ t.stamp && t.stamp ≤ d.cause.payable.stamp) &&
   [q.us,q.state].all (fun p =>
     p.boxes.taxableWithoutNUA + p.boxes.deferredNUA ≤ d.paidFromThisBalanceInOneRecipientTaxYear) &&
   ((q.us.election == q.state.election && q.us.includeNUA == q.state.includeNUA) ||
     q.separateCaliforniaChoiceAuthorizedAndTimely)

/-- Also give the regular-method comparator for the SAME distribution.
    Connected only for eligible participants; it never routes an
    ineligible payment to a special schedule. -/
def twoPensionTaxes (q : DistributionPair) : Option (DistributionTax × DistributionTax) := do
  if !checkedPair q || !sameAveraging (q.us.election,q.state.election) ||
      mayAverage q.payment != some true then none
  else
    let us ← distributionTax false q.us
    let ca ← distributionTax true q.state
    some (us,ca)

def JointChoice (q : DistributionPair) (v : DistributionTax × DistributionTax) :=
  checkedPair q ∧ SpecialEligible q.payment true ∧
    (averaging q.us.election ↔ averaging q.state.election) ∧
    TaxOnParts false q.us v.1 ∧ TaxOnParts true q.state v.2

theorem two_schedules_one_method (q : DistributionPair) (v : DistributionTax × DistributionTax) :
    twoPensionTaxes q = some v ↔ JointChoice q v := by
  cases v
  simp only [twoPensionTaxes,JointChoice,←one_receipt_two_routes,←no_second_election]
  split <;> simp [sameAveraging,Option.bind_eq_some_iff] at * <;> grind

/-- 2025 instructions for Form 1099-R box 3. Continuous active service
    from the first through the last month. The caller determines the
    ending event, including death, separation or disability as applicable.
    Partial years before 1974 count as years; thereafter count months. -/
structure OldService where
  first : California.Date
  last : California.Date
  deriving Repr, ToJson, FromJson

def wholeOldMonths (s : OldService) :=
  (min 1974 (s.last.year+1)-s.first.year)*12

def currentMonths (s : OldService) :=
  (12*s.last.year+s.last.month+1) - max (12*1974+1) (12*s.first.year+s.first.month)

def capitalInForm (s : OldService) (taxable : Nat) :=
  Savings.rounded (taxable * wholeOldMonths s) (wholeOldMonths s + currentMonths s)

def activeService (x : OldService × Nat) : Option (Nat × Nat × Nat) :=
  let s := x.1
  if s.first.valid && s.last.valid && s.first.stamp ≤ s.last.stamp then
    some (wholeOldMonths s,currentMonths s,capitalInForm s x.2)
  else none

def CountsBeforeAndAfter (s : OldService) (p q : Nat) :=
  (s.last.year < 1974 ∧ p+12*s.first.year=12*(s.last.year+1) ∧ q=0) ∨
  (s.first.year < 1974 ∧ 1974≤s.last.year ∧ p=12*(1974-s.first.year) ∧
      q=12*(s.last.year-1974)+s.last.month) ∨
  (1974≤s.first.year ∧ p=0 ∧
      q+s.first.month+12*s.first.year=12*s.last.year+s.last.month+1)

theorem annual_then_monthly (x : OldService × Nat) (v : Nat × Nat × Nat) :
    activeService x=some v ↔ x.1.first.valid ∧ x.1.last.valid ∧
      x.1.first.stamp ≤ x.1.last.stamp ∧ CountsBeforeAndAfter x.1 v.1 v.2.1 ∧
      v.1+v.2.1>0 ∧ v.2.2=Savings.rounded (x.2*v.1) (v.1+v.2.1) := by
  let s := x.1
  have count (p q : Nat) (b : s.first.valid) (e : s.last.valid)
      (days : s.first.stamp≤s.last.stamp) :
      (wholeOldMonths s=p ∧ currentMonths s=q) ↔ CountsBeforeAndAfter s p q ∧ p+q>0 := by
    have dm (d : California.Date) (h : d.valid) : 1≤d.month ∧ d.month≤12 ∧ d.day≤31 := by
      simp only [California.Date.valid,Bool.and_eq_true,decide_eq_true_eq] at h
      split at h <;> grind
    have a := dm _ b
    have z := dm _ e
    simp only [wholeOldMonths,currentMonths,CountsBeforeAndAfter,California.Date.stamp] at *
    omega
  obtain ⟨p,q,k⟩ := v
  simp only [s] at count
  simp [activeService,capitalInForm]
  grind

/-- A self-employed participant who entered in 1963 and became
    disabled under §72(m)(7) in December 2006. -/
def keoghService : OldService := ⟨⟨1963,1,1⟩,⟨2006,12,18⟩⟩

theorem two_boxes_same_fraction :
    activeService (keoghService,80000)=some (132,396,20000) ∧
    activeService (keoghService,76000)=some (132,396,19000) := by decide +kernel

def inheritedCash (method : PensionMethod) : DistributionPair :=
  let own : OneRecipient := ⟨⟨80000,capitalInForm keoghService 80000,0,0⟩,method,false,some ⟨2025,1,2⟩,0,0⟩
  let ca := {own with boxes := ⟨76000,capitalInForm keoghService 76000,0,0⟩}
  let event := {(inherited 1) with
    cause := {(oldEmployee 1) with employeeWithout401c1 := false,selfEmployed401c1 := true,disabled72m7 := true}}
  let pay := {(inheritedPayment 1) with event,yearsParticipatingBefore2025 := 44}
  ⟨pay,own,ca,true,false⟩
end TaxLaw.RetirementLaw
