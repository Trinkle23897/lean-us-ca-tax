import TaxLaw.CompanyBusinessTests
import TaxLaw.TheTaxablePeriod
import TaxLaw.IsAnEmployee
import TaxLaw.RiderBeforeAndAfter844

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (framed periodByYear transitional formerlyComputed)
open Conform (Numbered Period CompanyPeriod)

def numberedCorpRows (x : Numbered × String × Bool) : List Finding :=
  let r := framed x
  let showNumber (k : Numbered) := instructionIf (x.1 == k && r.isSome)
    (x.2.1 ++ " in " ++ Conform.referenceContext k)
  [instructionIf r.isSome "Use the context of the unqualified statutory number.",
   showNumber .division,showNumber .part,showNumber .chapter,showNumber .article]

def agencyNameRows (s : String) : List Finding :=
  let label := (Conform.agency s).getD ""
  [instructionIf (s == "Franchise Tax Board") label, instructionIf (s == "Board") label]

def periodLabel : Period → String
  | .payable => "Year for which franchise tax is payable."
  | .earlierIncome => "Use the earlier income year."
  | .computed => "Use the year for computing income."
  | .shortReturn => "Use the fractional income period."
  | .calendar => "Calendar year."
  | .fiscal => "Fiscal year."

def companyPeriodRows (income : Bool) (x : CompanyPeriod) : List Finding :=
  let r := periodByYear income x
  let old := transitional income x
  let valid := r.isSome
  let msg (yes : Bool) := instructionIf (valid && yes) (periodLabel (r.getD .computed))
  let specific := !income || old
  [msg specific ++ reviewIf (!valid) "Check covered tax and length of the period.",
   msg (specific && x.regime == .ch2),
   msg (specific && [Conform.TaxPart.ch1_5,.ch3,.ch4].contains x.regime),
   msg (specific && x.regime == .ch2_5)] ++
  if income then [msg (!old)]
  else [countIf valid x.lengthMonths, msg (formerlyComputed x)]

def employerPersonRows (x : DefinitionLaw.Work) : List Finding :=
  let a := DefinitionLaw.includesAgent (x.forPurpose,x.worker)
  let e := DefinitionLaw.status x
  [instructionIf (!a && e == some true) "Employee under the controlling Labor Code test." ++
    instructionIf (!a && e == some false) "Independent contractor under the controlling test." ++
    reviewIf e.isNone "Resolve test selection and facts under Labor Code §2775 and following provisions.",
   instructionIf a "Include the agent for this purpose under IRC §7701(a)(20)."]

def conventionsForCorporateTax (x : Bool × Bool × Bool) : List Finding :=
  [instructionIf (x.1 && (x.2.1 || x.2.2))
     "Individual membership or voting rights alone do not disqualify an otherwise qualifying church association.",
   instructionIf true "Read the reference to the title in IRC §7701(n) as Part 11."]

/-- The underlying coverage certification includes the §7702B
    consumer protection, policy and daily activity requirements. -/
def corporatePolicyRows (x : Conform.Policy × DefinitionLaw.Charges) : List Finding :=
  let ordinary := Conform.stateCoverage (.ordinaryOrEndowment x.1)
  let care := DefinitionLaw.termsOfRider true x.2
  [reviewIf ordinary.isNone "Check policy snapshots, applicable state law and material changes." ++
     instructionIf ordinary.isSome "Apply the Part 11 contract tests.",
   instructionIf (ordinary.any Prod.fst) "Life insurance contract.",
   instructionIf (ordinary.any Prod.snd) "Modified endowment contract.",
   instructionIf (care.isSome && x.2.qualifiedAdditionalCoverage)
      "Coverage independently qualifies as long-term care insurance.",
   instructionIf (care.any (·.scopeForAdditionalTermsOnly == .appliesToSection))
     "Use the section-specific life rider treatment without the PPA §844 changes." ++
     optionalAmount (care.map (·.increaseGuidelineLimitBy))]

def corporationActDates (t : Conform.Dates) : List Finding :=
  let ok := Conform.validDates t
  let tax := Conform.taxDate true t
  [instructionIf (ok && Conform.effective true t) "The act applies." ++
    instructionIf (ok && t.specificRule.isSome) "Use the specific operative rule." ++
    reviewIf (!ok) "Establish the occurrence, taxable year and act dates.",
   dateIf (ok && tax && t.specificRule.isNone) ⟨t.actEffective.year,1,1⟩,
   dateIf (ok && !tax && t.specificRule.isNone) t.actEffective]

def relatedPartLaws (x : String × Bool) : List Finding :=
  let law := x.1
  let speaks (k why : String) := instructionIf (law == k) why
  [instructionIf ((Conform.relatedLaws true).contains law) "Listed related law.",
   speaks "BPC 9891 ff." "Tax preparer rules.",
   speaks "Corp. 1502, 2204-2206, 6210, 6810, 8210, 8810" "Corporate officer statement penalty.",
   instructionIf (law == "Corp. 2104, 191(d)" && x.2)
     "Part 11 cannot be applied to the foreign lending institution limited to §191(d) activities here.",
   speaks "Gov. 15700-15702.1" "Franchise Tax Board authority.",
   speaks "RTC Part 10" "Personal Income Tax Law.",
   speaks "RTC Part 10.2" "Franchise and income tax administration.",
   speaks "RTC Part 10.7" "Taxpayers' Bill of Rights.",
   speaks "RTC Part 18" "Multistate Tax Compact."]

def franchiseStub (first : Bool) : CompanyPeriod :=
  ⟨.ch2_5,true,2000,first,true,true,6⟩
theorem transition_uses_first_year :
    periodByYear true (franchiseStub true) = some .shortReturn ∧
    periodByYear true (franchiseStub false) = some .payable ∧
    periodByYear false (franchiseStub true) = some .payable :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
