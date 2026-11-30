import TaxLaw.CorporateSituations
import TaxLaw.ExamplesOfCompanies
import TaxLaw.CompanyAndInvestorAmounts
import TaxLaw.DividendDeductionScreens

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open EnterpriseLaw
open California (Date)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def reviewIf (needed : Bool) (detail : String) : Finding :=
  [clause needed False (.review detail)]
def centsIf (yes : Bool) (n : Nat) : Finding :=
  [clause yes False (.cents n)]
def dateIf (yes : Bool) (d : Date) : Finding :=
  [clause yes False (.date d)]
def optionalDate (d : Option Date) := dateIf d.isSome (d.getD calendar25.begins)
def optionalAmount (n : Option Nat) := amountIf n.isSome (n.getD 0)

def nexusDetails (x : Nexus) : List Finding :=
  let valid := completeRows x
  let r := createReport x
  let factor := fun (k : FactorKind) (v : BothAmounts) =>
    shareIf valid v.caDollarFraction.1.toNat v.caDollarFraction.2 ++
      instructionIf (valid && v.triggered) s!"Above the lesser of ${threshold k} and 25% of the total."
  [instructionIf x.activeCAForPecuniaryGain "Active in-state transactions for gain or profit.",
   instructionIf (valid && r.doingUnder23101) "Doing business under §23101." ++
     reviewIf (!valid) "Check assigned amounts, lot identifiers and attribution fractions.",
   instructionIf (x.organizedInCA || x.commerciallyDomiciledCA) "California organization or commercial domicile.",
   factor .sales r.sales,factor .property r.property,factor .wages r.compensation,
   amountIf valid (threshold .sales) ++ amountIf valid (threshold .property),
   instructionIf valid "Index annually under §17041(h) starting with 2012.",
   instructionIf (valid && x.amounts.any (fun a => a.channel == .partnership || a.channel == .sCorp))
     "Distributive or pro rata shares enter each factor before comparison."]

def purchaseOfficeDetails (p : Petition) : List Finding :=
  let c := p.corporation
  let ok := verified p && p.asOf.stamp ≥ 19940101
  let r := officeOrder p
  let buy := ok && c.outsideUseBySelfOrAffiliateOnly
  let duties := buy && (groupOf c).all (·.dutiesLimitedToStatutoryProcurementOrAdvice)
  let term := inForce p
  [instructionIf (ok && r.eligibleForDiscretionaryOrder) "FTB may grant a determination." ++
   instructionIf (ok && r.noChapter2Business) "No Chapter 2 business under the order." ++
   instructionIf (ok && r.noChapter3Source) "No Chapter 3 source under the order." ++
   reviewIf (!verified p) "Check employees and dates of FTB determination.",
   instructionIf (buy && canAsk c) "Purchases exclusively for use outside California.",
   instructionIf (duties && usualStaff c ≤ 100) "General procurement staff within 100.",
   instructionIf (duties && plantStaff c ≤ 200) "Outside plant or facility staff within 200.",
   instructionIf (buy && usualStaff c + plantStaff c ≤ 200) "Combined staff within 200.",
   instructionIf (ok && c.employeesAttendingSchoolOnly) "School attendance is a permitted activity.",
   instructionIf (ok && p.petitionFiled) "The petition waives §19542 confidentiality for alleged facts and related evidence.",
   instructionIf (ok && term.isSome) "Determination continues while the criteria hold." ++
     optionalDate ((term.filter (fun d => ok && !d.metCriteriaOnOrBefore19780101)).map
       (fun d => Procedure.months d.effective 60)),
   optionalDate (if ok then r.confirmFactsOrExplainBy else none),
   instructionIf (buy && !c.otherUnitaryMembers.isEmpty) "Aggregate procurement staff throughout the unitary group.",
   instructionIf (ok && r.sellersAnnuallyReportAttributedCAEmployees) "Each vendor reports its in-state staff attributable to the outside plant annually.",
   instructionIf ok "Operative since January 1, 1994."]

inductive BusinessPresence where
  | nexus23101 (x : Nexus)
  | purchasing231015 (x : Petition)
  | shares23102 (x : Franchise.Passive)
  | convention23104 (x : Events)
  | duration23113 (x : Term)
  | dormant23114 (x : Term)
  deriving Repr, FromJson, ToJson
def businessPresencePlan : BusinessPresence → Plan Effect
  | .nexus23101 x => ⟨"23101",nexusDetails x⟩
  | .purchasing231015 x => ⟨"23101.5",purchaseOfficeDetails x⟩
  | .shares23102 p => ⟨"23102",[instructionIf (passive p) "No Chapter 2 doing business. Test registration and source income separately."]⟩
  | .convention23104 x => ⟨"23104",
    [instructionIf (conventionOnly x == some true) "Convention or trade show exception under Part 11." ++
      reviewIf (!completeEvents x) "Check all days and all §25105 group members.",
     centsIf (completeEvents x) (convention x).reportableGroupGrossCents]⟩
  | .duration23113 x => ⟨"23113",[instructionIf (validTerm x) "Chapter 2 can attach for all or part of a year." ++
      reviewIf (!validTerm x) "Check the full or short tax year."]⟩
  | .dormant23114 x =>
    let idle := formationYear x == some true
    ⟨"23114",[amountIf idle 0 ++ reviewIf (!validTerm x) "Check term and inactivity.",
      instructionIf idle "Skip this period in counting §23153(e) and (f)(1) taxable years."]⟩
abbrev companyBusinessTestsRule := readPlan businessPresencePlan
theorem companyBusinessTests_cases (k : String) (q : BusinessPresence) (v : Judgments Effect) :
    resolve (companyBusinessTestsRule k) q = some v ↔ permits (companyBusinessTestsRule k) q v :=
  prescribed_effect _ _ _

theorem fractional_nexus :
    (business (factsOf (outsider 0))).map (·.sales.triggered) = some false ∧
    (business (factsOf (outsider 1))).map (·.sales.triggered) = some true ∧
    conventionOnly (conventionGroup 0) = some true ∧
    conventionOnly (conventionGroup 1) = some false := by decide +kernel
theorem office_aggregation :
    (decision (candidate 0 true)).map (·.noChapter3Source) = some true ∧
    (decision (candidate 1 true)).map (·.noChapter3Source) = some false ∧
    (decision (candidate 0 false)).map (·.noChapter3Source) = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
