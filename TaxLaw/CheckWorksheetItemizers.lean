import TaxLaw.CheckFederalTaxes
import TaxLaw.CheckItemization

namespace TaxLaw.CheckWorksheetItemizers
open TaxLaw TaxCode.Individual StatutoryCheck

/-- Schedule A, line 5e, in twentieths of a cent. Count *backward* from
    the bottom of the $100,000-wide phaseout. All inputs are cents. -/
def line5e (mfs : Bool) (magi : Int) (paid : Nat) : Nat :=
  let below := min 10000000 ((if mfs then 35000000 else 60000000) - magi).toNat
  if mfs then min (paid * 20) (5000 * 2000 + 3 * below)
  else min (paid * 20) (10000 * 2000 + 6 * below)

theorem all_cents (s : Bool) (m : Int) (d : Nat) :
    min (20*d) (CheckFederalLevies.cap s m) = line5e s m d := by
  cases s <;> simp [line5e, CheckFederalLevies.cap, CheckFederalLevies.threshold] <;> omega

open CheckFederalLevies in
theorem capped_basket (p : Payor) (sales : Bool) (x : Tax) :
    classify p sales x = .subjectTo164Limit ↔
      personalLimit p = true ∧ x.imposedBy ∈ [.stateLocalDC,.possession,.eligibleTribe7871] ∧
      match x.assessed with
      | .real _ => ¬x.inBusinessOr212
      | .personal annual adValorem => annual ∧ adValorem ∧ ¬x.inBusinessOr212
      | .income _ => ¬sales
      | .warOrExcessProfits => True
      | _ => False := by
  simp only [classify, destination_exact]
  cases x.imposedBy <;> cases x.assessed <;> simp [destination, toCategory] <;> grind

open CheckFederalTaxes CheckFederalLevies CheckFederalSalesElection in
theorem section164 (x : Year) (sales : Nat)
    (ok : x.valid) (sc : salesCents x.payor x.agiDollars x.spouseMethod x.method = some sales) :
    ∃ y : Deductions, taxes.run (.deduction x) = .ordinary (.deductions y) ∧
      y.afterCapTwentiethsOfCent =
        if personalLimit x.payor then line5e (separate x.payor) (modified x) y.beforeCapCents
        else 20*y.beforeCapCents := by
  refine ⟨annual x sales, ?_, ?_⟩
  · change CheckFederalTaxes.run (.deduction x) = .ordinary (.deductions (annual x sales))
    simp [CheckFederalTaxes.run, ok, sc]
  · cases c : personalLimit x.payor <;> simp [annual, c, all_cents]

/-- The whole-dollar 1040 path rounds worksheet line 7 and, for separate
    spouses, line 10. Compare it with a single rounding at the end. -/
def roundedOnce (f : Filing) (m paid : Int) : Int :=
  ((line5e (decide (f = .mfs)) (100*m) (paid.toNat*100) : Int) + 1000) / 2000

theorem whole_dollar_error (h : Household) (m : Int) :
    let delta := B.saltDeduction h m - roundedOnce h.filing m h.stateLocalTaxes
    delta ≤ 1 ∧ delta ≥ -1 := by
  simp only [B.saltDeduction, B.saltCap, B.saltLimitAmount, B.saltBase, roundedOnce, line5e, roundDollar]
  cases f : h.filing <;> simp [B.saltThreshold] <;> omega

/-- Distances below saturation are in whole dollars here. Offsets 4 and
    14 account for rounding the *decrease*, then halving for MFS. -/
def dollars (status : Filing) (m paid : Int) : Int :=
  let remaining := min 100000 (max 0 ((if status = .mfs then 350000 else 600000) - m))
  min (max 0 paid) (if status = .mfs then 5000 + (3*remaining+14)/20
    else 10000 + (3*remaining+4)/10)

theorem dollars_exact (h : Household) (m : Int) :
    B.saltDeduction h m = dollars h.filing m h.stateLocalTaxes := by
  simp only [B.saltDeduction, B.saltCap, B.saltLimitAmount, B.saltBase, dollars, roundDollar]
  cases f : h.filing <;> simp [B.saltThreshold] <;> omega

theorem federal_election (x : Personal.Input) (p : Personal.Prepared) (elect : Bool) :
    let h := withScheduleCQbi p.h
    let y := (Personal.federal x p elect).line
    let e := p.events
    let salt := dollars h.filing (y.agi + e.excludedWages) h.stateLocalTaxes
    y.deduction = if elect then
        salt + B.mortgageDeduction h + B.charityDeduction h y.agi + B.medicalDeduction h y.agi +
        (e.gift.map (·.federal.propertyUsed)).getD 0 +
        (e.casualties?.map (·.federal.additionalIfItemizing)).getD 0 +
        (e.donations?.map (·.federal.beforeItemization)).getD 0 + Personal.investmentExpense e
      else y.standardDeduction := by
  dsimp only
  rw [← dollars_exact (withScheduleCQbi p.h)]
  rfl

theorem form6251_addback (x : Personal.Input) (p : Personal.Prepared) :
    let h := withScheduleCQbi p.h
    let u := Personal.federal x p true
    u.audit.line2a = dollars h.filing (u.line.agi+p.events.excludedWages) h.stateLocalTaxes := by
  let h := withScheduleCQbi p.h
  let agi := (Personal.agiSteps x h).agi
  change B.saltDeduction h agi = dollars h.filing (agi - p.events.excludedWages + p.events.excludedWages) h.stateLocalTaxes
  rw [Int.sub_add_cancel, dollars_exact]

def tableAmount (f : Filing) : Int :=
  if f = .mfj ∨ f = .qss then 504411 else if f = .hoh then 378310 else 252203

/-- Schedule CA, Part II, line 29. Compare the slopes *before* rounding.
    Line 3 is nonnegative on the certified domain. -/
def line9 (status : Filing) (agi base : Int) :=
  let excess := agi - tableAmount status
  if excess ≤ 0 ∨ base = 0 then 0
  else if 3*excess ≤ 40*base then (3*excess+25)/50
  else (4*base+2)/5

theorem indexed_amount (f : Filing) : California.threshold f = tableAmount f := by
  cases f <;> decide +kernel

theorem line29 (status : Filing) (agi total protectedItems : Int) (ok : protectedItems ≤ total) :
    California.limitation status agi total protectedItems = line9 status agi (total-protectedItems) := by
  simp only [California.limitation, California.percent, California.nearest, California.pos, indexed_amount, line9]
  split <;> (try split) <;> omega

open CheckItemization in
theorem year_required (x : Items) (h : ¬x.yearBegins.valid2025) : itemizers.run x = wrongYear := by
  simp [itemizers, StatutoryCheck.rule, CheckItemization.run, h]

open CheckItemization in
theorem section68_suspended (x : Items) (valid : x.yearBegins.valid2025) :
    let us := fun (e : Effect) => e.federalReduction = 0 ∧ e.federalItemized = x.federalItemsAfterOtherLimits
    match itemizers.run x with
    | .special e => us e ∧ e.stateReduction = 0 ∧ e.stateThreshold = none
    | .ordinary e => us e
    | _ => False := by
  simp only [itemizers, StatutoryCheck.rule, CheckItemization.run, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases x.estateOrTrust <;> simp [net]

open CheckItemization in
theorem both_schedules (x : Items) (year : x.yearBegins.valid2025)
    (ok : excluded x ≤ x.stateItemsAfterOtherLimits) :
    let r := line9 x.filing x.federalAGI
      (x.stateItemsAfterOtherLimits - (x.scheduleAMedical + x.scheduleAInvestmentInterest +
        x.scheduleACasualtyOrTheft + x.scheduleAGambling : Int))
    itemizers.run x = if x.estateOrTrust then
      .special ⟨0,x.federalItemsAfterOtherLimits,none,0,x.stateItemsAfterOtherLimits⟩
    else .ordinary ⟨0,x.federalItemsAfterOtherLimits,some (tableAmount x.filing),r,x.stateItemsAfterOtherLimits-r⟩ := by
  change CheckItemization.run x = _
  rw [CheckItemization.run]
  simp only [year, Bool.not_true, Bool.false_eq_true, ↓reduceIte, net, reduction, indexed_amount,
    line29 _ _ _ _ ok]
  rfl

def line2 (h : Household) (a : California.ItemInputs) (agi : Int) :=
  California.pos (h.medicalExpenses - California.portion (California.pos agi) 750) + a.otherProtectedFederal

theorem line540 (h : Household) (s : California.Facts) (agi ss : Int) (choice : Option Bool)
    (ok : line2 h s.items agi ≤ (California.itemized h s.items agi).beforeLimit) :
    let c := California.individual h s agi ss choice
    let total := c.itemizedDeduction.beforeLimit
    c.deduction = if c.itemizing then total-line9 h.filing agi (total-line2 h s.items agi)
      else c.standardDeduction := by
  let amount := (California.itemized h s.items agi).beforeLimit
  let c := California.individual h s agi ss choice
  change (if c.itemizing then amount - California.limitation h.filing agi amount (line2 h s.items agi)
          else c.standardDeduction) = _
  rw [line29 _ _ _ _ ok]
  rfl

/-- A synthetic joint return. SALT consists of $35,000 income tax and
    $18,000 real property tax. The couple itemizes in both jurisdictions. -/
def family : Personal.Input :=
  let h : Household := { filing := .mfj, head := ⟨40,false⟩, spouse := some ⟨44,false⟩,
                         wages := 550000, wagesSpouse := 260000, stateLocalTaxes := 53000,
                         mortgageInterest := 20000, charitableCash := 6000, medicalExpenses := 45250 }
  { base := {year := 2025, unresolved := [], household := h,
             california := {residence := .resident, items := {propertyPaid := 18000}},
             federalItemize := some true, californiaItemize := some true} }

def returns :=
  (Personal.calculate family).map fun result =>
    let f := result.federal
    let c := result.california
    [f.line.agi, f.audit.line2a, f.line.deduction, f.line.taxableIncome, c.itemizedDeduction.beforeLimit,
      c.itemizedDeduction.reduction, c.deduction, c.worldTaxable, c.itemizedDeduction.forAMT]

def taxesPaid : CheckFederalTaxes.Year :=
  { payor := .person .mfj, agiDollars := 550000, excluded911Cents := 0,
    excluded931Cents := 0, excluded933Cents := 0, anyForeignTaxCredit901 := false,
    method := .income, spouseMethod := none,
    levies := [⟨.stateLocalDC,.income 2025,2025,3500000,false,none,none,.own⟩,
               ⟨.stateLocalDC,.real 0,2025,1800000,false,none,none,.own⟩] }

def itemClaims : CheckItemization.Items :=
  ⟨⟨2025,1,1⟩,false,.mfj,550000,55000,48000,4000,0,0,0⟩

theorem personal_income_and_property (maxClaim property income : Nat) :
    let paid := property + income
    let federal := min paid maxClaim
    -- Schedule CA, Part II, 5e column C and 5a column B.
    federal + (paid - federal) - income = property := by omega

theorem joint_return :
    returns.toOption = some [550000,25000,55000,495000,48000,2735,45265,504735,26000] ∧
    (CheckFederalTaxes.annual taxesPaid 0).afterCapTwentiethsOfCent = 25000*2000 ∧
    CheckItemization.run itemClaims = .ordinary ⟨0,55000,some 504411,2735,45265⟩ := by decide +kernel

theorem rounding_matters :
    dollars .single 500005 50000 = 39998 ∧ roundedOnce .single 500005 50000 = 39999 ∧
    dollars .mfs 250004 50000 = 20000 ∧ roundedOnce .mfs 250004 50000 = 19999 := by decide +kernel

open CheckFederalTaxes in
theorem form2555_match (x : Year) (line44 line50 : Int) :
    let line45 := x.excluded911Cents - line44
    let worksheet := 100*x.agiDollars + x.excluded933Cents + line45 + line50 + x.excluded931Cents
    worksheet = modified x ↔ line44 = line50 := by
  simp only [modified]
  omega

theorem exclusions_matter :
    let agi := 45000000
    let line43 := 10000000
    let line44 := 1000000
    let line50 := 0
    line5e false (agi+line43) 5300000 = 25000*2000 ∧
    line5e false (agi+line43-line44+line50) 5300000 = 28000*2000 := by decide +kernel

/-- The state-only HSA adjustment belongs on Schedule CA, column C. -/
def accountHolder : Personal.Input :=
  { base := {year := 2025, unresolved := [],
             household := {filing := .single, head := ⟨55,false⟩, wages := 400000, stateLocalTaxes := 32000},
             california := {residence := .resident, items := {propertyPaid := 2000}},
             federalItemize := some true, californiaItemize := some true},
    hsa := some {coverage := List.replicate 12 .individual, personalContribution := 0,
                 codeW := 0, interestEarned := 0, distribution := 55000,
                 usedForQualifiedExpenses := 55000, eligibleStateMedical := 55000, penaltyExceptionAmount := 0} }

def hsaLines :=
  (Personal.calculate accountHolder).map fun result =>
    let fed := result.federal.line
    let h := accountHolder.base.household
    let paid := (accountHolder.hsa.map HSA.Account.eligibleStateMedical).getD 0
    let legacy := California.individual {h with medicalExpenses := h.medicalExpenses + paid}
      accountHolder.base.california fed.agi fed.taxableSocialSecurity (some true)
    let stateLines := fun (s : California.StateLine) =>
      let ca := s.itemizedDeduction
      [ca.beforeLimit, ca.reduction, ca.forRegular, ca.forAMT, s.worldAMTI, s.amt, s.netTax]
    ([fed.agi, B.medicalDeduction h fed.agi, fed.deduction, fed.amt, fed.netTax],
      stateLines legacy, stateLines result.california, result.california.netTax - legacy.netTax)

theorem hsa_excess (expenses agi : Int) (paid : Nat) :
    Personal.hsaMedicalDifference expenses agi paid =
      max 0 (paid - max 0 (California.portion (max 0 agi) 750 - expenses)) := by
  simp only [Personal.hsaMedicalDifference, California.pos]
  omega

theorem retains_column_c (h : Household) (a : California.ItemInputs) (agi : Int) (n : Nat) :
    let c := {a with medicalDifference := a.medicalDifference + Personal.hsaMedicalDifference h.medicalExpenses agi n}
    let now := California.itemized h c agi
    let prior := California.itemized h a agi
    let mixed := California.itemized {h with medicalExpenses := h.medicalExpenses+n} a agi
    now.beforeLimit = mixed.beforeLimit ∧ line2 h c agi = line2 h a agi ∧
    now.beforeLimit - now.forAMT = prior.beforeLimit - prior.forAMT := by
  simp only [California.itemized, Personal.hsaMedicalDifference, line2, true_and, California.pos]
  omega

theorem medical_boundary :
    Personal.hsaMedicalDifference 20000 400000 10000 = 0 ∧
    Personal.hsaMedicalDifference 20000 400000 10001 = 1 ∧
    Personal.hsaMedicalDifference 30001 400000 55000 = 55000 := by decide +kernel

theorem protected_interest (h : Household) (a : California.ItemInputs)
    (agi : Int) (m : Interest.Sides Interest.Limitation) :
    line2 h (Interest.stateItems a m) agi = line2 h a agi + m.us.allowed := by
  simp only [line2, Interest.stateItems]
  omega

/-- The qualified federal disaster amount is on Schedule A line 16.
    The corresponding ordinary CA loss enters line 28 only. -/
def disasterLines :=
  let b := accountHolder.base
  let x : Personal.Input := {base := {b with household := {b.household with wages := 280000}},
                             casualties? := some (Casualty.sample true false)}
  (Personal.calculate x).map fun y =>
    let c := y.california.itemizedDeduction
    [y.federal.line.belowTheLine, c.beforeLimit, c.reduction, c.forRegular]

theorem independent_federal (x : Personal.Input) (p : Personal.Prepared) (elect : Bool) (difference : Int) :
    let corrected := {p.state.items with medicalDifference := difference}
    Personal.federal x {p with state := {p.state with items := corrected}} elect =
      Personal.federal x p elect := by rfl

theorem hsa_worksheet :
    hsaLines.toOption = some ([400000,0,32000,0,100147],
      [27000,1600,25400,15000,385000,0,31308],
      [27000,8868,18132,25000,375000,0,32056],748) := by decide +kernel

theorem qualified_disaster :
    disasterLines.toOption = some [29500,3900,1668,2232] := by decide +kernel

end TaxLaw.CheckWorksheetItemizers
