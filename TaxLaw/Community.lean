import TaxLaw.Income

namespace TaxLaw.Community
open TaxCode.Individual Lean
/-! Pub. 555, Form 8958, FTB Pub. 737. One independent scenario
    for couples in California with only ordinary wages. The classification
    of each dollar, including tracing and separation, is an input. -/

def rule66a (married apart noJoint communityEarned transferred : Bool) :=
  married && apart && noJoint && communityEarned && !transferred

theorem spouses_apart (a j e t : Bool) :
    rule66a true a j e t = true ↔ a = true ∧ j = true ∧ e = true ∧ t = false := by
  simp [rule66a, and_assoc]

def assigned (first second : Nat) (exceptionApplies : Bool) : Nat × Nat :=
  if exceptionApplies then (first,second)
  else ((first+second)/2,(first+second)/2)

theorem split_balanced (a b : Nat) (e : Bool) (integral : (a+b)%2 = 0) :
    let r := assigned a b e
    r.1+r.2 = a+b ∧ (e = false → r.1 = r.2) ∧ (e = true → r = (a,b)) := by
  cases e <;> simp [assigned]; omega

inductive Relationship where
  | marriedSeparate | registeredJointCA | registeredSeparateCA
  deriving DecidableEq, Repr, ToJson, FromJson

structure Employee where
  age : Nat
  separateWage : Nat
  communityWage : Nat
  paidWages : Wages.W2
  deriving Repr, ToJson, FromJson

structure Pair where
  relationship : Relationship
  /-- Both full-year residents living together without dependents,
      exemptions from FICA, estimated payments, claimed credits or other
      tax items. Both take the standard deduction. -/
  cohabitingResidentsWagesOnly : Bool
  first : Employee
  second : Employee
  deriving Repr, ToJson, FromJson

def federalStatus (r : Relationship) : Filing :=
  if r == .marriedSeparate then .mfs else .single

def stateStatus (r : Relationship) : Filing :=
  if r == .registeredJointCA then .mfj else .mfs

theorem registered_status :
    federalStatus .registeredJointCA = .single ∧ stateStatus .registeredJointCA = .mfj ∧
    federalStatus .registeredSeparateCA = .single ∧ stateStatus .registeredSeparateCA = .mfs :=
  by decide +kernel

def resident : California.Facts := {residence := .resident, items := {propertyPaid := 0}}

def wageOnly (f : Filing) (e : Employee) (assignedShare : Nat) : Personal.Input :=
  let h : Household := {filing := f, head := {age := e.age}, wages := e.separateWage + assignedShare}
  {base := ⟨2025,[],h,resident,some false,some false⟩,
   wageBases := some ⟨e.paidWages,⟨0,0⟩⟩}

def taxes (j : Relationship) (a b : Household) : List California.StateLine :=
  if j == .registeredJointCA then
    let h := {a with filing := .mfj, spouse := some b.head, wages := a.wages+b.wages, wagesSpouse := b.wages}
    [California.individual h resident h.wages 0 (some false)]
  else
    [California.individual {a with filing := .mfs} resident a.wages 0 (some false),
     California.individual {b with filing := .mfs} resident b.wages 0 (some false)]

structure Result where
  filingUS : Filing
  filingCA : Filing
  firstUS : Personal.Federal
  secondUS : Personal.Federal
  california : List California.StateLine
  netTax : Int
  deriving Repr, ToJson

def calculate (c : Pair) : Except String Result := do
  let one := c.first
  let two := c.second
  if !c.cohabitingResidentsWagesOnly || (one.communityWage + two.communityWage)%2 ≠ 0 ||
      [one,two].any (fun e => e.age < 25 || e.age ≥ 65 || e.separateWage + e.communityWage < 32901 ||
        e.paidWages.medicare < e.separateWage + e.communityWage ||
        e.paidWages.oasdi ≠ min 176100 e.paidWages.medicare) then
    throw "Resolve community interests, fractional dollars, separate statutory relief or credit eligibility"
  let f := federalStatus c.relationship
  let shares := assigned one.communityWage two.communityWage false
  let a := wageOnly f one shares.1
  let b := wageOnly f two shares.2
  if min a.base.household.wages b.base.household.wages < 32901 then
    throw "Review community EIC and related low-income credits"
  let firstTax := (← Personal.calculate a).federal
  let secondTax := (← Personal.calculate b).federal
  let cal := taxes c.relationship a.base.household b.base.household
  return ⟨f, stateStatus c.relationship,firstTax,secondTax,cal,
    firstTax.line.netTax + secondTax.line.netTax + (cal.map California.StateLine.netTax).sum⟩

end TaxLaw.Community
