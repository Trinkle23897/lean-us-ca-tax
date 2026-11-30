import TaxLaw.BeforeIncomeTaxFiling
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (Taxpayer IndividualTest)

def incomeTest : Taxpayer → Option IndividualTest
 | .individual x _ => some x
 | _ => none

def ordinaryDuties (q : ReturnFile) : FilingRows :=
  let who := subject6012 q
  let t := q.ordinary
  let selected := incomeTest who
  let s := selected.getD (soleFiler2025 0)
  let regular := selected.isSome && !Returns.within6012f s
  let below := regular && s.ownGross<individualThreshold t
  let out := deniedExclusion s t
  let tax := sectionRequires t who
  [[clause True False (.dutyToFile tax)],
   [fileNotice (regular && s.ownGross≥exemptionAmount t) (!tax)
       "Individual must make a subtitle A return in ordinary threshold years."],
   [fileNotice (below && !s.married7703 && !t.surviving2a && !t.head2b) out "Use unmarried income exception."],
   [fileNotice (below && t.head2b) out "Use head-of-household income exception."],
   [fileNotice (below && t.surviving2a) out "Use surviving spouse income exception."],
   [fileNotice (regular && jointThresholdMet s t) out "Use common-home combined-income exception."],
   [fileNotice (regular && (s.spouseFilesSeparately || t.exemptionForSpouseAllowedAnother)) false
        "Spouse return or another taxpayer's spousal exemption prevents joint income exception."],
   [clause regular False (.boundary "Age-adjusted separate-status test" (individualThreshold t)),
    clause (regular ∧ s.jointPermitted) False (.boundary "Age-adjusted combined test" (jointThreshold t))],
   [fileNotice (regular && out) false "Set aside (A)'s individual filing exceptions."],
   [fileNotice (regular && t.dependent63c5) false "Check both dependent income measures."],
   [fileNotice (regular && t.dependent63c5 && t.unearned>t.minimum63c5A+t.allAdditionalForTaxpayer)
        false "Unearned income exceeds the dependent minimum plus additional deduction."],
   [fileNotice (regular && t.dependent63c5 && s.ownGross>s.standard63) false
        "Total gross exceeds the dependent's standard deduction."],
   [fileNotice (regular && t.zero63c6) false "Zero standard deduction disallows the exception."],
   [fileNotice regular false "Use the subsection's defined deduction and exemption terms."],
   [fileNotice regular false "Basic, additional and total deductions under §63(c)."],
   [clause regular False (.boundary "Exemption under §151(d), zero if (d)(2) applies" (exemptionAmount t))]]

structure EntityTriggers where
  corporation : Bool := false
  estate : Bool := false
  trust : Bool := false
  alienBeneficiary : Bool := false
  political : Bool := false
  association : Bool := false
  bankrupt : Bool := false
  waived : Bool := false
  exemptTrustInterest : Bool := false

def filerTypes : Taxpayer → EntityTriggers
 | .individual _ waive => {waived:=waive}
 | .company charge waive => {corporation:=charge,waived:=waive}
 | .estate gross nra => {estate:=gross≥600,alienBeneficiary:=nra}
 | .trust gross taxable nra => {trust:=gross≥600 || taxable,alienBeneficiary:=nra,exemptTrustInterest:=true}
 | .political527orFund active => {political:=active}
 | .homeowners528 active => {association:=active}
 | .bankruptcy7or11 gross minimum => {bankrupt:=gross≥minimum}

def entityDuties (q : ReturnFile) : FilingRows :=
  let t := filerTypes (subject6012 q)
  let make := orderedFiler q
  [[fileNotice t.corporation t.waived "Subtitle A corporation must file."],
   [fileNotice t.estate false "Estate has at least $600 gross income."],
   [fileNotice t.trust false "Trust has taxable income or at least $600 gross income."],
   [fileNotice t.alienBeneficiary false "Nonresident alien beneficiary independently requires a return."],
   [fileNotice t.political false "Political organization or §527(g) fund with §527 taxable income must file."],
   [fileNotice t.association false "§528 association with taxable income must file."],
   [fileNotice t.bankrupt false "Chapter 7 or 11 individual estate reached the exemption plus §63(c)(2)(C) threshold."],
   [fileNotice t.waived false "§871 individual or §881 corporation exempted under authorized regulations."],
   [clause (make = some .decedentRepresentative) False (.filingAgent .decedentRepresentative)],
   [clause (make = some .agentGuardianOrCustodian ∨ make = some .findAnotherPerson)
       q.partialReceiverByLaw (.filingAgent .agentGuardianOrCustodian)],
   [clause (make = some .corporationReceiverTrusteeOrAssignee) False
       (.filingAgent .corporationReceiverTrusteeOrAssignee),
    fileNotice (make == some .corporationReceiverTrusteeOrAssignee) false
       "Use corporate manner and form whether operating the property or not."],
   [clause (make = some .fiduciary) False (.filingAgent .fiduciary)],
   [fileNotice (q.jointFiduciaryCount≥2 && make.isSome) (!q.statementAndRegulationsSatisfied)
        "One joint fiduciary suffices with prescribed statement of knowledge and truth."],
   [clause (t.exemptTrustInterest ∧ q.exemptTrust408e) False
       (.includeDollars "Chapter 63 C or D partnership taxable share replaces gross items" (sharesFor6012 q))],
   [clause True False (.includeDollars "Add back §121 and §911 exclusions for the filing test"
         (q.addGain121+q.addIncome911))],
   [clause make.isSome False (.includeDollars "Report interest exempt under chapter 1" q.exemptInterest)],
   [fileNotice q.affiliatedCorporation false "Use chapter 6 for consolidated returns."]]

def interimDuties (q : ReturnFile) : FilingRows :=
  let p := subject6012 q
  let observed := incomeTest p
  let s := observed.getD (soleFiler2025 0)
  let special := observed.isSome && Returns.within6012f s
  let joint := special && s.jointPermitted
  let meets := s.ownGross+s.otherGross≤s.jointStandard63
  [[fileNotice special false "2018–2025 start date. Replace (a)(1) with (f).",
    fileNotice (special && s.ownGross>0) (!(sectionRequires q.ordinary p)) "Must file under (f)."],
   [fileNotice (special && !s.married7703 && s.ownGross≤s.standard63) false
       "Unmarried gross at or below the applicable standard deduction is excused here."],
   [fileNotice joint (!(meets && s.homeTogetherAtClose && !s.spouseFilesSeparately &&
       !s.eitherDependentUnearnedOverMinimum)) "Joint exception under (f)(2) applies."],
   [fileNotice (joint && meets) false "Combined gross within joint standard deduction."],
   [fileNotice (joint && s.homeTogetherAtClose) false "Common home at year-end."],
   [fileNotice joint s.spouseFilesSeparately "Spouse has not filed separately."],
   [fileNotice joint s.eitherDependentUnearnedOverMinimum
      "Neither filer a dependent with unearned income above §63(c)(5)(A)."]]

def federalFilingPlan (q : ReturnFile) : Plan FilingEffect :=
   ⟨"US:6012",ordinaryDuties q ++ entityDuties q ++ interimDuties q⟩

theorem whole_filing_decision (q : ReturnFile) :
   claimAt (decidePlan (federalFilingPlan q)) 0 0 =
     some (.enacted (.dutyToFile (orderedFiler q).isSome)) := by
  rw [decision_at]
  change some (.enacted (.dutyToFile (sectionRequires q.ordinary (subject6012 q))) : Judgment FilingEffect) = _
  cases h : sectionRequires q.ordinary (subject6012 q) <;> simp [orderedFiler,h]
end TaxLaw.CodeConstructionLaw
