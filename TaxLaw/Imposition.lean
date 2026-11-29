import TaxLaw.Whole
import TaxLaw.StateLiability
import TaxLaw.Company
import TaxLaw.Households

namespace TaxLaw.Imposition
open Investment TaxCode.Individual

structure Return8960 where
  person : Subject
  ledger : Ledger

def investmentTax (x : Return8960) := due x.person (net x.ledger)

theorem investment_branches (x : Return8960) :
    Rules.Clauses (x.person ≠ .other) (exempt x.person)
      0 (dollars (base x.person (net x.ledger))) 0 (investmentTax x) := by
  unfold Rules.Clauses investmentTax due
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have k : x.person = .other := by grind
    simp [k, exempt, base, dollars, roundDollar]
  · intro _ h; simp [h]
  · intro _ h; simp [h]

theorem on_form_1040 (x : Personal.Input) (p : Personal.Prepared) (it : Bool) (l : Ledger)
    (ledger : x.investment = some l) (noOther : x.otherInvestmentNet = 0) :
    let line := (Personal.federal x p it).line
    line.niit = investmentTax ⟨.filer p.h.filing line.agi p.events.excludedWages 0, l⟩ := by
  let h := withScheduleCQbi p.h
  let m := (Personal.agiSteps x h).agi
  have filing : h.filing = p.h.filing := by unfold h withScheduleCQbi; split <;> rfl
  change Personal.niit h m (x.otherInvestmentNet - if it then Personal.investmentExpense p.events else 0) x.investment =
    due (.filer p.h.filing (m - p.events.excludedWages) p.events.excludedWages 0) (net l)
  rw [ledger, noOther, ← filing, ← Personal.investment_lines]
  change Personal.niit h m 0 (some l) = _
  congr 1; omega

/-- RTC §17043(c) denies a reduction of THIS surtax by any of the
    three provisions. This does not preclude applying them elsewhere. -/
inductive Reduction where
  | credits17039 | filingOrIndex17041 | joint17045
  deriving DecidableEq
structure StateTax where
  begins : Nat
  taxable : Int
  asserted : List Reduction
  administeringUnderPart10point2 : Bool

def triggered (x : StateTax) := 20050101 ≤ x.begins ∧ 1000000 < x.taxable
instance (x : StateTax) : Decidable (triggered x) := inferInstanceAs (Decidable (_ ∧ _))

structure StateEffect where
  assessedAs : Nat
  denied : List Reduction
  surchargeCents : Nat
  dollarsOn540 : Int
  deriving DecidableEq

def finding (x : StateTax) (denied : List Reduction) : StateEffect :=
  let over := (x.taxable-1000000).toNat
  ⟨if x.administeringUnderPart10point2 then 17041 else 17043, denied, over, (over + 50) / 100⟩

def stateTax (x : StateTax) : Option StateEffect :=
  if triggered x then some { finding x x.asserted with
    dollarsOn540 := California.behavioralHealth x.taxable } else none

theorem health_branches (x : StateTax) :
    Rules.Clauses (triggered x) (x.asserted ≠ []) none
      (some (finding x [])) (some (finding x x.asserted)) (stateTax x) := by
  have amount (h : triggered x) : California.behavioralHealth x.taxable =
      (finding x x.asserted).dollarsOn540 := by
    unfold triggered at h
    simp only [California.behavioralHealth, California.pos, finding]; omega
  unfold Rules.Clauses stateTax
  by_cases h : triggered x
  · rw [ite_eq_left h, amount h]
    simp [h,finding]
  · simp [h]

theorem after_credits (h : Household) (c : California.Facts) (agi ss : Int) (it : Option Bool) :
    let r := California.individual h c agi ss it
    r.behavioralHealthTax = California.behavioralHealth r.source.taxable ∧
    r.totalTax = r.creditsUsed.left + r.amt + r.behavioralHealthTax + r.otherTaxes := ⟨rfl,rfl⟩

theorem administrative_only (x : StateTax) (h : triggered x) (d : List Reduction) :
    let a := {x with asserted := d, administeringUnderPart10point2 := true}
    let b := {x with asserted := [], administeringUnderPart10point2 := false}
    (stateTax a).map StateEffect.assessedAs = some 17041 ∧
    (stateTax b).map StateEffect.assessedAs = some 17043 ∧
    (stateTax a).map StateEffect.dollarsOn540 = (stateTax b).map StateEffect.dollarsOn540 := by
  unfold triggered at h
  simp [stateTax,triggered,h,finding]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem gain_effect :
    let amounts := fun active =>
      (Personal.calculate (Cases.proceeds active)).toOption.map
        fun q => (q.federal.line.niit, q.california.behavioralHealthTax, q.netTax)
    amounts false = some (3800,2943,570971) ∧ amounts true = some (380,2943,567551) := by decide +kernel

structure Company where
  facts : Corp.Liability
  taxable : Nat

inductive CorporateEffect where
  | outside
  | special (regime : Corp.Regime) (foreignLimit55 : Bool)
  | subjectTo882
  | imposed (exactCents dollars : Nat)
  deriving DecidableEq

def ordinaryCorp (s : Corp.Liability) := s.domestic && s.regime == .ordinary

def refer (x : Company) : CorporateEffect :=
  if x.facts.regime = .ordinary then .subjectTo882 else .special x.facts.regime (!x.facts.domestic)

def corporate (x : Company) : CorporateEffect :=
  if x.facts.regime = .noncorporate then .outside
  else if ordinaryCorp x.facts then .imposed (21*x.taxable) (California.Equity.federal1120 x.taxable).toNat
  else refer x

theorem normal (taxable : Nat) :
    (California.Equity.federal1120 taxable).toNat = (21*taxable+50)/100 := by
  unfold California.Equity.federal1120 California.percent California.nearest
  omega

theorem corporate_branches (x : Company) :
    Rules.Clauses (x.facts.regime ≠ .noncorporate) (ordinaryCorp x.facts = false)
      .outside (.imposed (21*x.taxable) ((21*x.taxable+50)/100)) (refer x) (corporate x) := by
  unfold Rules.Clauses corporate
  rw [normal]; grind

theorem other_return (r : Corp.Corporation2025) (h : ordinaryCorp r.us.liability = false) :
    Corp.calculate r = .error Corp.specialReturn := by
  have no : Corp.validateLiability r.us.liability = .error Corp.specialReturn := by
    unfold ordinaryCorp at h; simp [Corp.validateLiability, h]
  unfold Corp.calculate Corp.validate
  rw [no]; rfl

theorem ordinary_company (u : Corp.Federal) (n : Int) (ok : ordinaryCorp u.liability) :
    let r := Corp.federal n u
    corporate ⟨u.liability,r.loss.taxable⟩ = .imposed (21*r.loss.taxable) r.regular := by
  have k : u.liability.regime = .ordinary := by unfold ordinaryCorp at ok; grind
  simp only [corporate,ok,k,reduceCtorEq,↓reduceIte]
  rfl

inductive Tax where
  | investment | stateSurcharge | company | localLaw (rule : StateLiability.Kind)

def sectionKey (edition : String) : Tax → String
  | .investment => "US:1411"
  | .stateSurcharge => "CA:17043@" ++ edition
  | .company => "US:11"
  | .localLaw s => "CA:" ++ StateLiability.sectionId s ++ "@" ++ edition

/-- Expected normalized operative text. The importer reconstructs the text
    independently from each pinned source and has to prove exact equality. -/
def wording (key : String) : Tax → List (String × String)
  | .localLaw s => StateLiability.wording key s
  | .investment =>
    [(key ++ "/a",
      "Except as provided in subsection (e)—"),
     (key ++ "/a/1",
      "In the case of an individual, there is hereby imposed (in addition to any other tax imposed by this subtitle) for each taxable year a tax equal to 3.8 percent of the lesser of—"),
     (key ++ "/a/1/A",
      "net investment income for such taxable year, or"),
     (key ++ "/a/1/B",
      "the excess (if any) of—"),
     (key ++ "/a/1/B/i",
      "the modified adjusted gross income for such taxable year, over"),
     (key ++ "/a/1/B/ii",
      "the threshold amount."),
     (key ++ "/a/2",
      "In the case of an estate or trust, there is hereby imposed (in addition to any other tax imposed by this subtitle) for each taxable year a tax of 3.8 percent of the lesser of—"),
     (key ++ "/a/2/A",
      "the undistributed net investment income for such taxable year, or"),
     (key ++ "/a/2/B",
      "the excess (if any) of—"),
     (key ++ "/a/2/B/i",
      "the adjusted gross income (as defined in section 67(e)) for such taxable year, over"),
     (key ++ "/a/2/B/ii",
      "the dollar amount at which the highest tax bracket in section 1(e) begins for such taxable year."),
     (key ++ "/b",
      "For purposes of this chapter, the term “threshold amount” means—"),
     (key ++ "/b/1",
      "in the case of a taxpayer making a joint return under section 6013 or a surviving spouse (as defined in section 2(a)), $250,000,"),
     (key ++ "/b/2",
      "in the case of a married taxpayer (as defined in section 7703) filing a separate return, ½ of the dollar amount determined under paragraph (1), and"),
     (key ++ "/b/3",
      "in any other case, $200,000."),
     (key ++ "/c",
      "For purposes of this chapter—"),
     (key ++ "/c/1",
      "The term “net investment income” means the excess (if any) of—"),
     (key ++ "/c/1/A",
      "the sum of—"),
     (key ++ "/c/1/A/i",
      "gross income from interest, dividends, annuities, royalties, and rents, other than such income which is derived in the ordinary course of a trade or business not described in paragraph (2),"),
     (key ++ "/c/1/A/ii",
      "other gross income derived from a trade or business described in paragraph (2), and"),
     (key ++ "/c/1/A/iii",
      "net gain (to the extent taken into account in computing taxable income) attributable to the disposition of property other than property held in a trade or business not described in paragraph (2), over"),
     (key ++ "/c/1/B",
      "the deductions allowed by this subtitle which are properly allocable to such gross income or net gain."),
     (key ++ "/c/2",
      "A trade or business is described in this paragraph if such trade or business is—"),
     (key ++ "/c/2/A",
      "a passive activity (within the meaning of section 469) with respect to the taxpayer, or"),
     (key ++ "/c/2/B",
      "a trade or business of trading in financial instruments or commodities (as defined in section 475(e)(2))."),
     (key ++ "/c/3",
      "A rule similar to the rule of section 469(e)(1)(B) shall apply for purposes of this subsection."),
     (key ++ "/c/4",
      "In the case of a disposition of an interest in a partnership or S corporation—"),
     (key ++ "/c/4/A",
      "gain from such disposition shall be taken into account under clause (iii) of paragraph (1)(A) only to the extent of the net gain which would be so taken into account by the transferor if all property of the partnership or S corporation were sold for fair market value immediately before the disposition of such interest, and"),
     (key ++ "/c/4/B",
      "a rule similar to the rule of subparagraph (A) shall apply to a loss from such disposition."),
     (key ++ "/c/5",
      "The term “net investment income” shall not include any distribution from a plan or arrangement described in section 401(a), 403(a), 403(b), 408, 408A, or 457(b)."),
     (key ++ "/c/6",
      "Net investment income shall not include any item taken into account in determining self-employment income for such taxable year on which a tax is imposed by section 1401(b)."),
     (key ++ "/d",
      "For purposes of this chapter, the term “modified adjusted gross income” means adjusted gross income increased by the excess of—"),
     (key ++ "/d/1",
      "the amount excluded from gross income under section 911(a)(1), over"),
     (key ++ "/d/2",
      "the amount of any deductions (taken into account in computing adjusted gross income) or exclusions disallowed under section 911(d)(6) with respect to the amounts described in paragraph (1)."),
     (key ++ "/e",
      "This section shall not apply to—"),
     (key ++ "/e/1",
      "a nonresident alien, or"),
     (key ++ "/e/2",
      "a trust all of the unexpired interests in which are devoted to one or more of the purposes described in section 170(c)(2)(B).")]
  | .stateSurcharge =>
    [(key ++ "/0",
      "(a) For each taxable year beginning on or after January 1, 2005, in addition to any other taxes imposed by this part, an additional tax shall be imposed at the rate of 1 percent on that portion of a taxpayer’s taxable income in excess of one million dollars ($1,000,000)."),
     (key ++ "/1",
      "(b) For purposes of applying Part 10.2 (commencing with Section 18401) of Division 2, the tax imposed under this section shall be treated as if imposed under Section 17041."),
     (key ++ "/2",
      "(c) The following shall not apply to the tax imposed by this section:"),
     (key ++ "/3",
      "(1) The provisions of Section 17039, relating to the allowance of credits."),
     (key ++ "/4",
      "(2) The provisions of Section 17041, relating to filing status and recomputation of the income tax brackets."),
     (key ++ "/5",
      "(3) The provisions of Section 17045, relating to joint returns.")]
  | .company =>
    [(key ++ "/a",
      "A tax is hereby imposed for each taxable year on the taxable income of every corporation."),
     (key ++ "/b",
      "The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income."),
     (key ++ "/c",
      "Subsection (a) shall not apply to a corporation subject to a tax imposed by—"),
     (key ++ "/c/1",
      "section 594 (relating to mutual savings banks conducting life insurance business),"),
     (key ++ "/c/2",
      "subchapter L (sec. 801 and following, relating to insurance companies), or"),
     (key ++ "/c/3",
      "subchapter M (sec. 851 and following, relating to regulated investment companies and real estate investment trusts)."),
     (key ++ "/d",
      "In the case of a foreign corporation, the taxes imposed by subsection (a) and section 55 shall apply only as provided by section 882.")]

structure Duty where
  tax : Tax
  version : Evidence.Anchor
  edition : String
  operativeBody : List (String × String)
  key : version.key = sectionKey edition tax
  text : operativeBody = wording version.key tax

def draft (p : Duty) : Whole.Draft :=
  match p.tax with
  | .localLaw s =>
      let r := StateLiability.model s
      ⟨p.version,2025,r.spec,r.run,r.correct⟩
  | .investment => ⟨p.version,2025,
      ⟨Return8960,Int,(fun x => x.person ≠ .other),(fun x => exempt x.person),
        (fun _ => 0),(fun x => dollars (base x.person (net x.ledger))),(fun _ => 0)⟩,
      investmentTax,investment_branches⟩
  | .stateSurcharge => ⟨p.version,2025,
      ⟨StateTax,Option StateEffect,triggered,(fun x => x.asserted ≠ []),
        (fun _ => none),(fun x => some (finding x [])),(fun x => some (finding x x.asserted))⟩,
      stateTax,health_branches⟩
  | .company => ⟨p.version,2025,
      ⟨Company,CorporateEffect,(fun x => x.facts.regime ≠ .noncorporate),
        (fun x => ordinaryCorp x.facts = false),(fun _ => .outside),
        (fun x => .imposed (21*x.taxable) ((21*x.taxable+50)/100)),refer⟩,
      corporate,corporate_branches⟩

end TaxLaw.Imposition
