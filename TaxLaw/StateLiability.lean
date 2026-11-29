import TaxLaw.LocalReading
import TaxLaw.Company

namespace TaxLaw.StateLiability
open California Enterprise

/-! Independent bases of charge. These are the rates and periods applicable
    to the 2025 calendar-year model. In particular, the §23151(f)(1) change
    from the previous to the current income year has already taken place.
    Exemption, nexus, tax base and Chapter 2 liability need their own tests. -/
inductive Entity where
  | other | corporation | bank | financial
  deriving DecidableEq

structure Firm where
  kind : Entity
  doesBusiness : Bool
  sourceIncome : Bool
  chapter2Measured : Bool
  exempt : Bool
  income : Nat
  minimum23153 : Nat

inductive Tax where
  | franchise | income | financialRate
  deriving DecidableEq

def reached (t : Tax) (x : Firm) : Bool :=
  x.kind != .other && match t with
  | .franchise => x.doesBusiness
  | .income => x.sourceIncome
  | .financialRate => x.kind == .bank || x.kind == .financial

def barred (t : Tax) (x : Firm) : Bool :=
  match t with
  | .franchise => x.exempt || x.kind == .bank || x.kind == .financial
  | .income => x.exempt || x.kind == .bank || x.chapter2Measured
  | .financialRate => x.exempt

inductive Consequence where
  | noneHere
  | regular (dollars : Int)
  | rateOnly (per10000 : Int)
  | reviewFinancial
  deriving DecidableEq

/-- A rate modifier alone does not establish jurisdiction. An income-only
    financial corporation needs separate industry review, as in Corp.calculate. -/
def expected (t : Tax) (x : Firm) : Consequence :=
  let a := ((x.income : Int)*884+5000)/10000
  match t with
  | .franchise => .regular (max x.minimum23153 a)
  | .income => if x.kind = .financial then .reviewFinancial else .regular a
  | .financialRate => .rateOnly (884+200)

def firmTax (t : Tax) (x : Firm) : Consequence :=
  if !reached t x || barred t x then .noneHere else
  let a := portion x.income (cRate false)
  match t with
  | .franchise => .regular (max x.minimum23153 a)
  | .income => if x.kind = .financial then .reviewFinancial else .regular a
  | .financialRate => .rateOnly (cRate true)

theorem company_branches (t : Tax) (x : Firm) :
    Rules.Clauses (reached t x) (barred t x)
      .noneHere (expected t x) .noneHere (firmTax t x) := by
  cases t <;> unfold Rules.Clauses firmTax expected <;>
    simp [portion,nearest,cRate] <;> grind

theorem never_twice (x : Firm) (samePeriod : x.chapter2Measured) :
    firmTax .income x = .noneHere := by simp [firmTax,barred,samePeriod]

theorem schedule_100 (p : Corporation) :
    let line := corporate p
    line.regular = max (minimum p.status)
      ((line.taxable * (884 + if p.financial then 200 else 0) + 5000)/10000) := by
  have rate : cRate p.financial = 884 + if p.financial then 200 else 0 := by
    cases p.financial <;> rfl
  change max (minimum _) (portion (corporate p).taxable (cRate _)) = _
  rw [rate]
  rfl

/-! Presumption, burden of producing proof, and ultimate exemption are
    separate questions. 'certificateTaken' means a resale certificate
    from this purchaser. Good faith and statutory form are later tests. -/
structure EvidenceOfSale where
  grossReceipts : Bool
  tangible : Bool
  forDeliveryHere : Bool
  contraryEstablished : Bool
  certificateTaken : Bool

def covered (useTax : Bool) (x : EvidenceOfSale) :=
  if useTax then x.tangible && x.forDeliveryHere else x.grossReceipts

structure Burden where
  presumed : Bool
  sellerMustStillProve : Bool
  deriving DecidableEq

def evidence (useTax : Bool) (x : EvidenceOfSale) : Burden :=
  let presumption := covered useTax x && !x.contraryEstablished
  ⟨presumption, presumption && x.tangible && !x.certificateTaken⟩

theorem burden_branches (useTax : Bool) (x : EvidenceOfSale) :
    Rules.Clauses (covered useTax x) (x.contraryEstablished ∨ x.certificateTaken)
      ⟨false,false⟩ ⟨true,x.tangible⟩ ⟨!x.contraryEstablished,false⟩ (evidence useTax x) := by
  unfold Rules.Clauses evidence
  cases covered useTax x <;> cases x.contraryEstablished <;> cases x.certificateTaken <;> simp

theorem receipt_alone (useTax : Bool) (x : EvidenceOfSale) (d : Date) (c : Retail.Certificate)
    (received : x.certificateTaken) (defect : Retail.resaleProof c = false) :
    (evidence useTax x).sellerMustStillProve = false ∧
    (Retail.treatment d (.resale c)).toOption = none := by
  simp [evidence, received, Retail.treatment, defect, Except.toOption]

/-! §2619. Calendar comes from the county. Include an ordinance or
    resolution closing the next business day early or in full. -/
structure TimeOfPayment where
  second : Bool
  term : Secured.Term

def eligibleCalendar (q : TimeOfPayment) :=
  q.term.effectiveClosingMinute < 1440 && q.term.nonBusinessDates.all Date.valid

def closed (q : TimeOfPayment) :=
  !(Secured.openDay q.term.nonBusinessDates (Secured.dateOfDelinquency q.second))

def endOfDay (q : TimeOfPayment) (day : Date) : Secured.Moment :=
  ⟨day, max 1020 q.term.effectiveClosingMinute⟩

def nextDay (q : TimeOfPayment) :=
  (Secured.adjusted q.second q.term.nonBusinessDates).map (endOfDay q)

def deadline (q : TimeOfPayment) :=
  if eligibleCalendar q then nextDay q else none

theorem deadline_branches (q : TimeOfPayment) :
    Rules.Clauses (eligibleCalendar q) (closed q)
      none (some (endOfDay q (Secured.dateOfDelinquency q.second))) (nextDay q) (deadline q) := by
  refine ⟨?_,?_,?_⟩
  · intro invalid; simp [deadline,invalid]
  · intro ok originalDate
    have h : Secured.openDay q.term.nonBusinessDates (Secured.dateOfDelinquency q.second) := by
      simpa [closed] using originalDate
    simp [deadline,ok,nextDay,Secured.open_original _ _ h]
  · intro ok _; simp [deadline,ok]

theorem consecutive_closures :
    Secured.adjusted true [⟨2026,4,10⟩,⟨2026,4,13⟩] = some ⟨2026,4,14⟩ := by decide +kernel

/-! §2621 per entry on the secured roll. A possessory interest is
    counted in its own category. An assessment alone can create an entry. -/
inductive EntryType where
  | real | possessory | crossSecuredPersonal | other
  deriving DecidableEq

structure Charge where
  kind : EntryType
  secondDelinquentOnSecuredRoll : Bool
  hasValuation : Bool
  specialAssessment : Bool
  actual : Nat
  authorized : Nat

def cost (c : Charge) := min 5500 (min c.actual c.authorized)
def assessable (c : Charge) :=
  c.secondDelinquentOnSecuredRoll && c.kind != .other && (c.hasValuation || c.specialAssessment)

def charge (c : Charge) := if assessable c then cost c else 0

theorem notice_branches (c : Charge) :
    Rules.Clauses (c.secondDelinquentOnSecuredRoll ∧ c.kind ≠ .other)
      (c.hasValuation = false) 0 (cost c) (if c.specialAssessment then cost c else 0)
      (charge c) := by
  unfold Rules.Clauses charge assessable
  grind

theorem per_entry (c : Charge) :
    charge c ≤ 5500 ∧ charge c ≤ c.actual ∧ charge c ≤ c.authorized := by
  unfold charge cost; split <;> omega

theorem notice_bill (owed actual authorized : Nat) (late : 0 < owed) :
    Secured.gross owed (min actual authorized) true true - Secured.gross owed 0 true true =
      charge ⟨.real,true,true,false,actual,authorized⟩ := by
  simp [Secured.gross,Property.delinquencyCents,late,charge,assessable,cost]

/-! §§6051 and 6201 are base charges. Their historical schedule alone
    does not determine the all-in rate, nor a retailer's duty to collect.
    Dates must denote the relevant transaction, not remittance. -/
def rate (useTax : Bool) (stamp : Nat) : Nat :=
  if stamp < 19330801 then 0
  else if stamp < 19350701 then (if useTax then 0 else 25000)
  else if stamp < 19430701 then 30000
  else if stamp < 19490701 then 25000
  else if stamp < 19670801 then 30000
  else if stamp < 19720701 then 40000
  else if stamp < 19730701 then 37500
  else if stamp < 19731001 then 47500
  else if stamp < 19740401 then 37500
  else 47500

theorem later_rate (u : Bool) (d : Nat) (post : 19740401 ≤ d) : rate u d = 47500 := by
  unfold rate; repeat' split
  all_goals omega

structure Transaction where
  day : Date
  tangibleFromRetailer : Bool
  retailInThisState : Bool
  purchasedForAndUsedHere : Bool
  receiptsCents : Nat
  salesPriceCents : Nat
  treatment : Sales.Treatment
  exemptUse6401 : Bool

def taxableEvent (u : Bool) (t : Transaction) :=
  t.day.valid && t.tangibleFromRetailer &&
    (if u then t.purchasedForAndUsedHere && t.day.stamp ≥ 19350701
     else t.retailInThisState && t.day.stamp ≥ 19330801)

def excludedSale (u : Bool) (t : Transaction) :=
  Sales.exempt t.treatment || (u && t.exemptUse6401)

def basis (useTax : Bool) (x : Transaction) :=
  if useTax then x.salesPriceCents else x.receiptsCents

/-- Numerator in millionths of a cent. Round only after combining rates,
    applicable partial exemptions and district treatment. -/
def baseLevy (useTax : Bool) (t : Transaction) : Nat :=
  if taxableEvent useTax t && !excludedSale useTax t then
    basis useTax t * rate useTax t.day.stamp else 0

theorem sales_branches (useTax : Bool) (t : Transaction) :
    Rules.Clauses (taxableEvent useTax t) (excludedSale useTax t) 0
      (basis useTax t * rate useTax t.day.stamp) 0 (baseLevy useTax t) := by
  unfold Rules.Clauses baseLevy; grind

/-- Includes the other 2025 components. The Local Revenue Fund 2011
    allocation is already inside the 4.75% base, not a new tax. -/
theorem applied_rate (base eligible district : Nat) (u : Bool) (d : Date)
    (year : d.year = 2025) :
    Sales.gross base eligible (Sales.statewide+district) =
      (base*(rate u d.stamp + 2500+5000+5000+12500+district) - eligible*39375+500000)/1000000 := by
  have post : 19740401 ≤ d.stamp := by unfold Date.stamp; omega
  rw [later_rate u _ post]
  rfl

def salesCharge (useTax : Bool) : LocalReading.Reading :=
  ⟨⟨Transaction,Nat,(fun t => taxableEvent useTax t),(fun t => excludedSale useTax t),
    (fun _ => 0),(fun t => basis useTax t * rate useTax t.day.stamp),(fun _ => 0)⟩,
    baseLevy useTax,sales_branches useTax⟩

inductive Kind where
  | retailBase | useBase
  | privilege | incomeOnly | bankRate | salesProof | useProof | deadline | recordFee

def sectionId : Kind → String
  | .retailBase => "6051"
  | .useBase => "6201"
  | .deadline => "2619"
  | .recordFee => "2621"
  | .salesProof => "6091"
  | .useProof => "6241"
  | .privilege => "23151"
  | .bankRate => "23186"
  | .incomeOnly => "23501"

def firm (t : Tax) : LocalReading.Reading :=
  ⟨⟨Firm, Consequence, (fun x => reached t x), (fun x => barred t x),
    (fun _ => .noneHere),expected t,(fun _ => .noneHere)⟩,firmTax t,company_branches t⟩

def sale (useTax : Bool) : LocalReading.Reading :=
  ⟨⟨EvidenceOfSale,Burden,(fun x => covered useTax x),(fun x => x.contraryEstablished ∨ x.certificateTaken),
    (fun _ => ⟨false,false⟩), (fun x => ⟨true,x.tangible⟩),
    (fun x => ⟨!x.contraryEstablished,false⟩)⟩, evidence useTax, burden_branches useTax⟩

def model : Kind → LocalReading.Reading
  | .retailBase => salesCharge false
  | .useBase => salesCharge true
  | .privilege => firm .franchise
  | .incomeOnly => firm .income
  | .bankRate => firm .financialRate
  | .salesProof => sale false
  | .useProof => sale true
  | .deadline => ⟨⟨TimeOfPayment, Option Secured.Moment, (fun q => eligibleCalendar q),
      (fun q => closed q), (fun _ => none), (fun q => some (endOfDay q (Secured.dateOfDelinquency q.second))),
      nextDay⟩, deadline, deadline_branches⟩
  | .recordFee => ⟨⟨Charge,Nat, (fun c => c.secondDelinquentOnSecuredRoll ∧ c.kind ≠ .other),
      (fun c => c.hasValuation = false), (fun _ => 0), cost,
      (fun c => if c.specialAssessment then cost c else 0)⟩, charge, notice_branches⟩

/-- The case interpretations above cover 2025 or FY 2025–26.
    Printed historical rates are retained for text and version checks. -/
def wording (key : String) : Kind → List (String × String)
  | .deadline =>
    [(key ++ "/0",
      "If December 10 or April 10 falls on Saturday, Sunday or a legal holiday, the time of delinquency is at 5 p.m., or the close of business, whichever is later, on the next business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section.")]
  | .recordFee =>
    [(key ++ "/0",
      "After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of up to fifty-five dollars ($55), but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:"),
     (key ++ "/1",
      "(a) Real property, except possessory interests."),
     (key ++ "/2",
      "(b) Possessory interests."),
     (key ++ "/3",
      "(c) Personal property cross-secured to real property."),
     (key ++ "/4",
      "The cost shall be collected even though the property appears on the roll due to a special assessment and no valuation of the property is given.")]
  | .salesProof =>
    [(key ++ "/0",
      "For the purpose of the proper administration of this part and to prevent evasion of the sales tax it shall be presumed that all gross receipts are subject to the tax until the contrary is established. The burden of proving that a sale of tangible personal property is not a sale at retail is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale.")]
  | .useProof =>
    [(key ++ "/0",
      "For the purpose of the proper administration of this part and to prevent evasion of the use tax and the duty to collect the use tax, it shall be presumed that tangible personal property sold by any person for delivery in this State is sold for storage, use, or other consumption in this State until the contrary is established. The burden of proving the contrary is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale.")]
  | .privilege =>
    [(key ++ "/0",
      "(a) With the exception of banks and financial corporations, every corporation doing business within the limits of this state and not expressly exempted from taxation by the provisions of the Constitution of this state or by this part, shall annually pay to the state, for the privilege of exercising its corporate franchises within this state, a tax according to or measured by its net income, to be computed at the rate of 7.6 percent upon the basis of its net income for the next preceding income year, or if greater, the minimum tax specified in Section 23153."),
     (key ++ "/1",
      "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a)."),
     (key ++ "/2",
      "(c) For calendar or fiscal years ending in 1980 to 1986, inclusive, the rate of tax shall be 9.6 percent."),
     (key ++ "/3",
      "(d) For calendar or fiscal years ending in 1987 to 1996, inclusive, and for any income year beginning before January 1, 1997, the tax rate shall be 9.3 percent."),
     (key ++ "/4",
      "(e) For any income year beginning on or after January 1, 1997, and before the income year identified in subparagraph (A) of paragraph (1) of subdivision (f), the tax rate shall be 8.84 percent. The change in rate provided in this subdivision shall be made without proration otherwise required by Section 24251."),
     (key ++ "/5",
      "(f) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:"),
     (key ++ "/6",
      "(A) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153."),
     (key ++ "/7",
      "(B) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153."),
     (key ++ "/8",
      "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153.")]
  | .bankRate =>
    [(key ++ "/0",
      "For taxable years ending on or after December 31, 1995, the rate of tax on banks and financial corporations shall be the rate of tax specified in Section 23151, plus 2 percent.")]
  | .incomeOnly =>
    [(key ++ "/0",
      "(a) There shall be imposed upon every corporation, other than a bank, for each taxable year, a tax at the rate of 7.6 percent upon its net income derived from sources within this state on or after January 1, 1937, other than income for any period for which the corporation is subject to taxation under Chapter 2 (commencing with Section 23101), according to or measured by its net income."),
     (key ++ "/1",
      "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a)."),
     (key ++ "/2",
      "(c) For calendar or fiscal years ending after December 31, 1979, the rate of tax shall be the rate specified for those years by Section 23151.")]
  | .retailBase =>
    [(key ++ "/0", "For the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 21/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on or after August 1, 1933, and to and including June 30, 1935, and at the rate of 3 percent thereafter, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter.")]
  | .useBase =>
    [(key ++ "/0", "An excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 1, 1935, for storage, use, or other consumption in this state at the rate of 3 percent of the sales price of the property, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter.")]

end TaxLaw.StateLiability
