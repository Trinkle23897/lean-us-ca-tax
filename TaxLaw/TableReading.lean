import TaxLaw.IRS
import TaxLaw.Whole

namespace TaxLaw.Printed
open TaxCode.Individual TaxCode.Forms.ScheduleD

theorem federal (f : Filing) (x : Int) (lo : 0 ≤ x) (hi : x < 100000) :
    entry f x irs.lines = some (C.line16Tax f x) := by
  simpa [C.line16Tax, hi] using lookup_exact irs.lines 0 100000 irs.checked f x lo hi

/-- The jurisdictions can have different statuses and different taxable incomes.
    The federal income is ordinary, without reduced-rate gains or dividends. -/
theorem paired (i : Inputs) (s : Filing) (z : Int)
    (lo : 0 ≤ i.ti) (hi : i.ti < 100000) (lower : 1 ≤ z) (upper : z ≤ 100000)
    (ordinary : i.r28 = 0 ∧ i.u1250 = 0 ∧ i.qd = 0 ∧ i.ncg0 ≤ 0) :
    entry i.filing i.ti irs.lines = some (Capital.regular i) ∧
    California.listedTax s z California.published.rows = some (California.regularTax s z) := by
  refine ⟨?_, California.ftb_table_every_dollar s z lower upper⟩
  have h : max 0 i.ncg0 = 0 := by omega
  simp [Capital.regular, C.regularTax, w10, w6, w9, w7, w2, ordinary, h, federal _ _ lo hi]

end TaxLaw.Printed

namespace TaxLaw.TableReading
open TaxCode.Individual TableUse

/-- Federal income must already be computed under §63. A further worksheet
    prevents a direct assignment of the table amount to line 16 or 31.
    The worksheet can still refer to the tables for part of the calculation. -/
structure Facts where
  context : Context
  filing : Filing
  taxable : Int
  itemizes : Bool
  furtherWorksheet : Bool

def federalUse (ceiling : Filing → Int) (extendToItemizers : Bool) (x : Facts) :=
  decide (20000 ≤ ceiling x.filing ∧ 0 ≤ x.taxable ∧ x.taxable ≤ ceiling x.filing) &&
    (!x.itemizes || extendToItemizers)

/-- 2025 instructions implement the ceiling on whole dollars. They extend
    §3 to itemizers. These are annual inputs, not permanent statutory amounts. -/
def listed (ca : Bool) (x : Facts) : Bool :=
  if ca then decide (1 ≤ x.taxable ∧ x.taxable ≤ 100000)
  else federalUse (fun _ => 99999) true x

theorem federal_limits (ceiling : Filing → Int) (extend : Bool) (x : Facts)
    (h : federalUse ceiling extend x) :
    20000 ≤ ceiling x.filing ∧ x.taxable ≤ ceiling x.filing ∧ (x.itemizes → extend) := by
  unfold federalUse at h; grind

inductive Result where
  | noPublishedRow | barred | worksheet
  | assigned (taxTreatedAs : String) (ordinaryTax : Option Int)
  deriving DecidableEq, Repr

def charge (ca : Bool) := if ca then "CA:17041" else "US:1"

def published (ca : Bool) (x : Facts) :=
  if ca then California.listedTax x.filing x.taxable California.published.rows
  else Printed.entry x.filing x.taxable Printed.irs.lines

def tax (ca : Bool) (x : Facts) :=
  if ca then California.regularTax x.filing x.taxable else C.line16Tax x.filing x.taxable

def special (ca : Bool) (x : Facts) :=
  if excepted ca x.context then Result.barred else .worksheet

def outcome (ca : Bool) (x : Facts) : Result :=
  if !listed ca x then .noPublishedRow
  else if excepted ca x.context then .barred
  else if x.furtherWorksheet then .worksheet
  else .assigned (charge ca) (some (tax ca x))

theorem published_tax (ca : Bool) (x : Facts) (h : listed ca x) :
    published ca x = some (tax ca x) := by
  cases ca <;> simp only [published, tax, Bool.false_eq_true, ↓reduceIte]
  · simp [listed, federalUse] at h
    exact Printed.federal _ _ h.1 (by omega)
  · simp [listed] at h
    exact California.ftb_table_every_dollar _ _ h.1 h.2

theorem branches (ca : Bool) (x : Facts) :
    Rules.Clauses (listed ca x) (excepted ca x.context ∨ x.furtherWorksheet)
      .noPublishedRow (.assigned (charge ca) (published ca x)) (special ca x) (outcome ca x) := by
  by_cases h : listed ca x
  · rw [published_tax ca x h]
    unfold Rules.Clauses outcome special; grind
  · simp [Rules.Clauses, outcome, h]

theorem cutoff (x : Facts) (equal : x.taxable = 100000) :
    listed false x = false ∧ listed true x = true ∧
    tax false x = C.scheduleTax x.filing 100000 ∧
    published true x = some (California.regularTax x.filing 100000) := by
  have ca : listed true x := by simp [listed, equal]
  rw [published_tax _ _ ca]
  simp [listed, equal, federalUse, tax, C.line16Tax]

theorem zero_CA (f : Filing) : California.regularTax f 0 = 0 := by
  cases f <;> decide +kernel

/-- The FTB clips its end intervals to 1–50 and 99,951–100,000.
    The nominal progression is $100 for all interior rows. -/
theorem progression (x : Int) (first : 51 ≤ x) (last : x + 100 ≤ 99950) :
    California.taxInput (x + 100) = California.taxInput x + 100 := by
  unfold California.taxInput; omega

theorem reject_joint (ca : Bool) (x : Personal.Input) (h : excepted ca x.tableContext) :
    Personal.calculate x = .error errorMessage := by
  apply Personal.no_unresolved_amount
  unfold Personal.prepare Personal.prepareBook; rw [disallowed ca _ h]; rfl

theorem distribution_differs (x : Facts) (ordinaryYear : x.context.kind = .individual)
    (distribution : x.context.specialDistribution) (us : listed false x)
    (state : listed true x) (direct : x.furtherWorksheet = false) :
    outcome true x = .barred ∧ outcome false x = .assigned "US:1" (published false x) := by
  rw [published_tax _ _ us]
  simp [outcome, excepted, charge, ordinaryYear, distribution, us, state, direct]

/-- Operative text in reading order, including the continuation of §3(a)(1).
    Typographic whitespace is normalized. Headings and numbers are carried
    by the official subdivision keys. -/
def wording (ca : Bool) (key : String) : List (String × String) :=
  if ca then
    [(key ++ "/0",
      "(a) In lieu of the tax imposed under Section 17041, individuals with taxable income of such amounts as prescribed by the Franchise Tax Board, shall compute their taxes under tax tables prescribed by the Franchise Tax Board. The tax tables shall reflect the tax imposed under Section 17041 in income progressions of not less than one hundred dollars ($100), giving effect to the marital or other status of the individual. For purposes of this part, the tax imposed by this section shall be treated as tax imposed by Section 17041."),
     (key ++ "/1",
      "(b) Subdivision (a) shall not apply to any of the following:"),
     (key ++ "/2",
      "(1) An individual to whom subdivision (b) of Section 17504 (relating to the tax on lump-sum distributions) applies for the taxable year."),
     (key ++ "/3",
      "(2) An individual making a return under Section 443(a)(1) of the Internal Revenue Code for a period of less than 12 months on account of a change in annual accounting period."),
     (key ++ "/4",
      "(3) An estate or trust.")]
  else
    [(key ++ "/a/1",
      "In lieu of the tax imposed by section 1, there is hereby imposed for each taxable year on the taxable income of every individual—"),
     (key ++ "/a/1/A",
      "who does not itemize his deductions for the taxable year, and"),
     (key ++ "/a/1/B",
      "whose taxable income for such taxable year does not exceed the ceiling amount,"),
     (key ++ "/a/1",
      "a tax determined under tables, applicable to such taxable year, which shall be prescribed by the Secretary and which shall be in such form as he determines appropriate. In the table so prescribed, the amounts of the tax shall be computed on the basis of the rates prescribed by section 1."),
     (key ++ "/a/2",
      "For purposes of paragraph (1), the term “ceiling amount” means, with respect to any taxpayer, the amount (not less than $20,000) determined by the Secretary for the tax rate category in which such taxpayer falls."),
     (key ++ "/a/3",
      "The Secretary may provide that this section shall apply also for any taxable year to individuals who itemize their deductions. Any tables prescribed under the preceding sentence shall be on the basis of taxable income."),
     (key ++ "/b",
      "This section shall not apply to—"),
     (key ++ "/b/1",
      "an individual making a return under section 443(a)(1) for a period of less than 12 months on account of a change in annual accounting period, and"),
     (key ++ "/b/2",
      "an estate or trust."),
     (key ++ "/c",
      "For purposes of this title, the tax imposed by this section shall be treated as tax imposed by section 1."),
     (key ++ "/d",
      "Whenever it is necessary to determine the taxable income of an individual to whom this section applies, the taxable income shall be determined under section 63."),
     (key ++ "/e",
      "For computation of tax by Secretary, see section 6014.")]

structure Duty where
  ca : Bool
  version : Evidence.Anchor
  edition : String
  operativeBody : List (String × String)
  key : version.key = if ca then "CA:17048@" ++ edition else "US:3"
  text : operativeBody = wording ca version.key

/-- This models the liability under a filed return. §6014 is a reference
    to an additional service by the Secretary, not a second tax. Scope,
    §63 income, rate category and eligibility are separate obligations. -/
def model (d : Duty) : Whole.Specification where
  Case := Facts
  Effect := Result
  applies := fun x => listed d.ca x
  exception := fun x => excepted d.ca x.context ∨ x.furtherWorksheet
  outside := fun _ => .noPublishedRow
  ordinary := fun x => .assigned (charge d.ca) (published d.ca x)
  special := special d.ca

def draft (d : Duty) : Whole.Draft :=
  ⟨d.version, 2025, model d, outcome d.ca, branches d.ca⟩

end TaxLaw.TableReading
