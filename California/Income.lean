import California.SpecialIncome

namespace California
open TaxCode.Individual Lean

/-- Schedule CA (540NR) Part II 27E and Schedule P (540NR) 26−27+29−31.
    Residency, community allocation and income source have to be determined first. -/
structure Source where
  agi : Int
  amtAdjustment : Int
  deriving FromJson, ToJson, Repr

inductive Residence where
  | resident
  | partYear (source : Source)
  | nonresident (source : Source)
  deriving FromJson, ToJson, Repr

def Residence.source? : Residence → Option Source
  | .resident => none
  | .partYear s | .nonresident s => some s

structure Facts where
  residence : Residence
  items : ItemInputs
  spouseDependent : Bool := false
  adjustments : Adjustments := {}
  preferences : Preferences := {}
  claims : Claims := {}
  child : Option ChildTax := none
  parent3803 : List Nat := []   -- excess already included in AGI
  early : Early := {}
  otherTax34 : Nat := 0         -- qualified G-1 or 5870A amount
  otherTax63 : Nat := 0         -- excludes 3805P
  deriving FromJson, ToJson, Repr

structure Allocation where
  agi : Int
  deduction : Int
  taxable : Int
  regular : Int
  exemptionShare : Int
  earnedShare : Int
  amti : Int
  tmt : Int
  deriving ToJson, Repr

/-- 540NR lines 31–39 and Schedule P (540NR) lines 24–43. The negative total
    taxable income exception for refundable credits is 3514 worksheet 4. -/
-- RTC 17041 17055 17304 17951
def allocate (loc : Residence) (agi deduction worldTax amtItem amti tmt : Int) : Allocation :=
  let worldTI := pos (agi - deduction)
  match loc.source? with
  | none => ⟨agi, deduction, worldTI, worldTax, 10000, 10000, amti, tmt⟩
  | some src =>
    let ded := portion deduction (share src.agi agi)
    let ti := pos (src.agi - ded)
    let rate := if worldTI ≤ 0 then 0 else nearest (worldTax * 10000) worldTI
    let fraction := share ti worldTI
    let earnFrac :=
      if agi < deduction then 10000 - share (agi - deduction - (src.agi - ded)) (deduction-agi)
      else fraction
    let amtAGI := src.agi + src.amtAdjustment
    let caAMTI := amtAGI - portion amtItem (share amtAGI (amti + amtItem))
    let caTMT := portion (pos caAMTI) (share tmt amti)
    ⟨src.agi, ded, ti, portion ti rate, fraction, earnFrac, caAMTI, caTMT⟩

structure StateLine where
  worldAGI : Int
  standardDeduction : Int
  itemizedDeduction : Itemized
  itemizing : Bool
  deduction : Int
  worldTaxable : Int
  worldRegular : Int
  worldAMTI : Int
  source : Allocation
  exemptionCredit : Int
  creditsUsed : CreditUse
  amt : Int
  behavioralHealthTax : Int
  otherTaxes : Int
  totalTax : Int
  refundable : Refundables
  otherRefundable : Int
  netTax : Int
  deriving ToJson, Repr

/-- Income tax only, before withholding and estimated payments. The 540 use
    tax, voluntary contributions and mandate penalty are separate accounts. -/
def individual (h : Household) (c : Facts) (fedAGI taxableSS : Int)
    (elect : Option Bool) : StateLine :=
  let f := h.filing
  let agi := stateAGI h c.adjustments fedAGI taxableSS
  let std := standard h c.spouseDependent c.items.dependentExtraEarned
  let it := itemized h c.items fedAGI
  let itemizing := elect.getD (decide (std < it.forRegular))
  let ded := if itemizing then it.forRegular else std
  let worldTI := pos (agi - ded)
  let ordinary := match c.child with
    | some k => childTax k f worldTI itemizing
    | none => regularTax f worldTI
  let parent := (c.parent3803.filterMap parentElection).map Prod.snd
  let reg := ordinary + parent.sum
  let amtItem := if itemizing then it.forAMT else 0
  let amti := fullAMTI f (agi - amtItem + c.preferences.net)
  let tmt := tentative f amti c.preferences.limitedChildEarnings
  let a := allocate c.residence agi ded reg amtItem amti tmt
  let exemptions := exemption h c.spouseDependent fedAGI
  let used := min a.regular (portion exemptions a.exemptionShare)
  let line35 := a.regular - used + c.otherTax34
  let credits := c.claims
  let fullBase := pos (reg - exemptions) + c.otherTax34
  let fam := familyCredit f fullBase credits.family
  let senior := seniorHead h.head.age agi worldTI credits.seniorHistory
  let care := (credits.care.map fun k => careCredit k f fedAGI).getD 0
  let below := renter f agi credits.rent + portion fam a.exemptionShare +
    portion senior a.exemptionShare + adoption credits.adoptionCosts
  let use := creditsUsed credits care below line35 a.tmt a.agi
  let amt := pos (addAMT a.regular a.tmt - credits.unusedSolarAgainstAMT)
  let bht := behavioralHealth a.taxable
  let extras := distributionTaxes c.early + c.otherTax63
  let total := use.left + amt + bht + extras
  let refs := (credits.earned.map fun k => refundables h fedAGI k a.earnedShare).getD {}
  let net := total - refs.eitc - refs.young - refs.foster - credits.otherRefundable
  ⟨agi, std, it, itemizing, ded, worldTI, reg, amti, a, used, use, amt, bht,
    extras, total, refs, credits.otherRefundable, net⟩

/-- These preconditions only check representability. They cannot verify legal facts. -/
def checkState (h : Household) (c : Facts) (elect : Option Bool)
    (s : StateLine) : Except String Unit := do
  if (h.filing == .mfj) != h.spouse.isSome then throw "Joint return requires spouse, others omit it"
  if c.spouseDependent && h.spouse.isNone then throw "Missing spouse"
  if h.filing == .mfs && elect.isNone then throw "Specify coordinated California MFS election"
  if c.items.propertyPaid > h.stateLocalTaxes then throw "Property component exceeds paid SALT"
  if c.adjustments.treasuryInterest > h.taxableInterest ||
      c.adjustments.otherStateMunicipalInterest > h.taxExemptInterest then
    throw "Interest split exceeds its federal total"
  if c.preferences.business.isNone && h.seIncome != 0 then
    throw "Schedule P requires aggregate business receipts and income"
  if c.parent3803.any (fun n => (parentElection n).isNone) then throw "Ineligible 3803 amount"
  if c.claims.otherState.any (fun a => a.otherAGI == 0) ||
      (!c.claims.otherState.isEmpty && (s.source.agi ≤ 0 || c.otherTax34 > 0)) then
    throw "Schedule S denominator or special distribution needs review"
  if let some src := c.residence.source? then
    if (s.worldAGI ≤ 0 && src.agi > 0) || (s.worldTaxable == 0 && s.source.taxable > 0) ||
        (s.worldAMTI ≤ 0 && s.source.amti > 0) then
      throw "540NR mixed signs or zero denominator require a separate worksheet"
    if s.worldAGI == s.deduction && c.claims.earned.isSome then
      throw "3514 proration at exactly zero total taxable income needs review"
  if let some e := c.claims.earned then
    if e.daysInCalifornia > 365 || (e.childUnderSix && e.qualifyingChildren == 0) then
      throw "Inconsistent 3514 inputs"

end California
