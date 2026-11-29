import TaxLaw.IncomeSitus
import TaxLaw.Income

namespace TaxLaw.ResidencyFlow
open Residency TaxCode.Individual Lean
set_option maxRecDepth 100000

/-- No separate property wages. CA and federal community assignments
    have been established, including nonapplication of IRC §66. -/
structure Spouse where
  age : Nat
  wages : Nat
  caWagesIfNonresident : Nat
  w2 : Wages.W2
  facts : Facts
  presumption : Presumption
  deriving Repr, ToJson, FromJson

structure Couple where
  first : Spouse
  second : Spouse
  verifiedWholeYearStatusCommunityWagesOnlyNoReliefOrForeignClaims : Bool
  deriving Repr, ToJson, FromJson

def worldHalf (m : Couple) := (m.first.wages + m.second.wages)/2

def share (m : Couple) (here : Bool) :=
  if here then worldHalf m else (m.first.caWagesIfNonresident + m.second.caWagesIfNonresident)/2

def bothHere (m : Couple) (a b : Bool) := share m a + share m b

theorem community_once (m : Couple) (a b : Bool)
    (h : (m.first.wages + m.second.wages) % 2 = 0)
    (k : (m.first.caWagesIfNonresident + m.second.caWagesIfNonresident) % 2 = 0) :
    bothHere m true true = m.first.wages + m.second.wages ∧
    bothHere m false false = m.first.caWagesIfNonresident + m.second.caWagesIfNonresident ∧
    (a ≠ b → 2*bothHere m a b = m.first.wages + m.second.wages +
        m.first.caWagesIfNonresident + m.second.caWagesIfNonresident) := by
  cases a <;> cases b <;> simp [bothHere,share,worldHalf] <;> omega

def blank (h : Household) (loc : California.Residence) : Personal.Input :=
  {base := ⟨2025,[],h,{residence := loc, items := {propertyPaid := 0}},some false,some false⟩}

def separate (e : Spouse) (m : Couple) (here : Bool) : Personal.Input :=
  let h := {filing := .mfs, head := {age := e.age}, wages := worldHalf m : Household}
  let x := blank h (if here then .resident else .nonresident ⟨share m here,0⟩)
  {x with wageBases := some ⟨e.w2,⟨0,0⟩⟩}

def joint (m : Couple) (a b : Bool) : Personal.Input :=
  let h : Household :=
    {filing := .mfj, head := {age := m.first.age}, spouse := some {age := m.second.age},
     wages := m.first.wages + m.second.wages, wagesSpouse := m.second.wages}
  let x := blank h (if a && b then .resident else .nonresident ⟨bothHere m a b,0⟩)
  {x with wageBases := some ⟨m.first.w2,m.second.w2⟩}

structure Comparison where
  firstFinding : Finding
  secondFinding : Finding
  joint : Personal.Output
  firstMFS : Personal.Output
  secondMFS : Personal.Output
  combinedSeparateNet : Int
  deriving Repr, ToJson

def compare (x : Couple) : Except String Comparison := do
  let a := x.first
  let b := x.second
  if !x.verifiedWholeYearStatusCommunityWagesOnlyNoReliefOrForeignClaims ||
       (a.wages+b.wages)%2 != 0 || (a.caWagesIfNonresident+b.caWagesIfNonresident)%2 != 0 ||
       worldHalf x < 33000 || [a,b].any (fun e => e.age < 25 || e.age ≥ 65 || e.caWagesIfNonresident > e.wages) then
    throw "Review community split, status, credit eligibility and wage source"
  let some hereA := finalStatus a.presumption a.facts | throw "Residence of first spouse is unresolved"
  let some hereB := finalStatus b.presumption b.facts | throw "Residence of second spouse is unresolved"
  let j ← Personal.calculate (joint x hereA hereB)
  let (left,right) ← Personal.separatePair (separate a x hereA) (separate b x hereB)
  return ⟨determine 2025 a.facts,determine 2025 b.facts,j,left,right,left.netTax + right.netTax⟩

-- FTB Pub. 1031, 2025 ed., ex. 3, pp. 4–5. Only the wages and
-- their allocation come from the example. Age, exact duration, W-2
-- bases, deductions and absence of other claims are illustrative.
def away : Facts := ⟨.outside,true,true,none,.none,.work assignment⟩
def stay : Facts := ⟨.inside,true,false,some false,.none,.ordinary⟩

def teachers : Couple :=
  ⟨⟨35,80000,0,⟨80000,80000⟩,away,⟨false,false⟩⟩,
   ⟨36,30000,30000,⟨30000,30000⟩,stay,⟨true,false⟩⟩,true⟩

theorem publication_1031 :
    ((compare teachers).toOption.map fun s =>
       ((s.joint.california.worldAGI,s.joint.california.source.agi),
        (s.firstMFS.california.worldAGI,s.firstMFS.california.source.agi),
        (s.secondMFS.california.worldAGI,s.secondMFS.california.source.agi))) =
       some ((110000,70000),(55000,15000),(55000,55000)) := by decide +kernel

/-- Each interval ends just before the next begins. Cash flows
    (whole dollars) are reported in the interval of recognition.
    No preferred-rate adjustments, competing bases or net losses. -/
inductive Payment where
  | wage (amount : Nat) (workdays : California.Enterprise.Factor) (protection : Situs.Protection)
  | portfolio (amount : Nat) (connection : Situs.Intangible) (classification : Situs.Investment)
  | pension (taxable otherwiseSourcedHere : Nat) (kind : Situs.Plan)
  deriving Repr, ToJson, FromJson

def world (h : Household) : Payment → Household
  | .wage n _ _ => {h with wages := h.wages+n}
  | .pension n _ _ => {h with pensions := h.pensions+n}
  | .portfolio n _ s =>
    match s.receipt with
    | .short => {h with shortTermGains := h.shortTermGains+n}
    | .long => {h with longTermGains := h.longTermGains+n}
    | .ordinaryDividend => {h with ordinaryDividends := h.ordinaryDividends+n}
    | .qualifiedDividend => {h with
        ordinaryDividends := h.ordinaryDividends+n, qualifiedDividends := h.qualifiedDividends+n}
    | .interest => {h with taxableInterest := h.taxableInterest+n}
    | .other => h

def source (resident : Bool) : Payment → Option Int
  | .wage n days p => do
    let base ← California.Sourcing.wages n resident days
    return if resident then base else Situs.gross ⟨true,base,p⟩
  | .portfolio n a s =>
    if Situs.valid s && s.receipt != .other then some (Situs.share n resident a s) else none
  | .pension n primaFacie p =>
    if primaFacie > n then none else if resident then some n
    else some (if Situs.canExclude ⟨true,20250101,true,p⟩ then 0 else primaFacie)

theorem protected_source (a : Nat) (d : California.Enterprise.Factor) (p : Situs.Protection)
    (pr : p ≠ .notProtected) (s : Int) (ok : source false (.wage a d p) = some s) :
    s = 0 := by
  unfold source at ok
  cases h : California.Sourcing.wages a false d <;> simp [h,Situs.gross,pr] at ok
  omega

structure Period where
  days : Nat
  test : Facts
  income : List Payment
  deriving Repr, ToJson, FromJson

structure Timeline where
  age : Nat
  presumption : Presumption
  periods : List Period
  payroll : Wages.W2
  -- Status and amounts apply throughout their interval. Workday
  -- allocation, same taxable basis for both systems, pension lines,
  -- NIIT class, no penalties/FEIE/claims, and completeness confirmed.
  verifiedIntervalsUSResidentSingleAndNoOtherAdjustments : Bool
  deriving Repr, ToJson, FromJson

structure Slice where
  finding : Finding
  resident : Bool
  amountHere : Int
  deriving DecidableEq, Repr, ToJson

def period (p : Presumption) (s : Period) : Option Slice := do
  if s.days == 0 then none else
  let here ← finalStatus p s.test
  let v ← s.income.mapM (source here)
  return ⟨determine 2025 s.test,here,v.sum⟩

theorem missing_basis (p : Presumption) (s : Period) (no : finalStatus p s.test = none) :
    period p s = none := by simp [period, no]

def location (rows : List Slice) : California.Residence :=
  let src : California.Source := ⟨(rows.map (·.amountHere)).sum,0⟩
  if rows.all (·.resident) then .resident
  else if rows.any (·.resident) then .partYear src else .nonresident src

structure Result where
  findings : List Slice
  taxes : Personal.Output
  deriving Repr, ToJson

def file (x : Timeline) : Except String Result := do
  if !x.verifiedIntervalsUSResidentSingleAndNoOtherAdjustments || x.age < 25 ||
      (x.periods.map (·.days)).sum ≠ 365 then
    throw "Check complete 2025 intervals and simplified individual return assumptions"
  let some rows := x.periods.mapM (period x.presumption)
    | throw "Review residence, workday sourcing, retirement or portfolio classification"
  let all := x.periods.flatMap (·.income)
  let h := all.foldl world {filing := .single, head := {age := x.age}}
  if h.wages < 33000 || (h.pensions > 0 && x.age < 60) then throw "Review refundable credits or early distributions"
  let input := blank h (location rows)
  let tax ← Personal.calculate {input with wageBases := some ⟨x.payroll,⟨0,0⟩⟩}
  return ⟨rows,tax⟩

def elsewhere : Facts := ⟨.outside,false,false,some false,.none,.ordinary⟩

def partnership (rate : Nat) : Situs.Investment :=
  let p : Situs.Ratios := ⟨83000,5000,2000,100000,rate,100000⟩
  ⟨.listed .stockOrConvertible,.partner p,.long,false,false⟩

def movedInvestor (qualifyingIncome : Nat) : Timeline :=
  let stock := Payment.portfolio 25000 ⟨true,false,false,false⟩ (partnership qualifyingIncome)
  ⟨42,⟨false,false⟩,[⟨152,stay,[.wage 50000 ⟨100,100⟩ .notProtected]⟩,
    ⟨213,elsewhere,[.wage 50000 ⟨14,140⟩ .notProtected,stock]⟩],⟨100000,100000⟩,true⟩

def retired (years : Nat) : Timeline :=
  let payment := Payment.pension 20000 20000 (.nonqualified3121v2c ⟨true,true,false,years,false,false⟩)
  ⟨62,⟨false,false⟩,[⟨365,elsewhere,[.wage 100000 ⟨80,200⟩ .notProtected,payment]⟩],⟨100000,100000⟩,true⟩

def allocated (s : Timeline) := (file s).toOption.map fun r =>
  (r.taxes.federal.line.agi,r.taxes.california.source.agi)

theorem business_and_retirement :
    allocated (movedInvestor 90000) = some (125000,55000) ∧
    allocated (movedInvestor 89999) = some (125000,80000) ∧
    allocated (retired 10) = some (120000,40000) ∧
    allocated (retired 9) = some (120000,60000) := by decide +kernel

end TaxLaw.ResidencyFlow
