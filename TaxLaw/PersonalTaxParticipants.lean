import TaxLaw.OpenAndClosedDefinitions
import TaxLaw.IsAnEmployee
import TaxLaw.RiderBeforeAndAfter844
import TaxLaw.ResidentDates
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw


def ventureRoles (v : Conform.Venture) : List EstimateLine :=
  let covered := Conform.unincorporatedVenture v || v.treatedAs == .partnership
  [taxUnless (v.unincorporated && v.carriesVenture) ([.trust,.estate,.corporation].contains v.treatedAs)
     "Include this venture in the partnership definition.",
   taxLine (covered && v.memberOrPartner) "Member is a partner.",
   taxLine (covered && v.ownsCapitalInterest && v.capitalMaterial) "Recognize the capital owner, including a donee."]

structure PublicPartnershipYear where
  startYear : Nat
  interest : Conform.PublicInterest
  deriving Repr, ToJson, FromJson

def publicPartnershipRows (y : PublicPartnershipYear) : List EstimateLine :=
  let x := y.interest
  let regime := y.startYear ≥ 1998
  let ready := regime && Conform.testedPTP x
  let binding := ready && Conform.elected87 x
  let value := Conform.ptp x
  [taxUnless (ready && Conform.traded x) (binding || Conform.passiveGross x)
       "Classify as a corporation under §7704." ++
     missingEstimate (!ready) "Establish classification, yearly qualified income and election history. Check the earlier version for pre-1998 years.",
   taxLine binding "An electing 1987 partnership pays the §23038.5 tax instead." ++
     baseLine binding value.partnershipTaxCA,
   taxLine regime "Apply the 1997 amendment.",
   taxLine (y.startYear ≥ 2010) "Use §7704(d) qualifying income to the same extent as for federal purposes." ++
     taxLine (ready && Conform.passiveGross x) "Qualifying income and history satisfy the exception.",
   taxLine (y.startYear ≥ 2010) "Apply the amendment to subdivision (d)."]

def computationYear (q : Bool × Bool) : List EstimateLine :=
  let p := Conform.personalPeriod q.1 q.2
  [taxLine (p == .calendar) "Calendar year." ++ taxLine (p == .fiscal) "Established fiscal year.",
   taxLine (p == .shortReturn) "Use the period of the required fractional return."]

def residentLegRows (l : Assess.Leg) : List EstimateLine :=
  let x := Assess.factsFor l
  let result := Assess.localStatus l
  let valid := Assess.legDates l
  let inOffice := result == some .office
  let away := result == some .safeHarbor
  let personal := match x.absence with
    | .ordinary => none | .work w | .accompany _ _ w => some w
  let employed := match x.absence with | .work _ => true | _ => false
  let companion := match x.absence with | .accompany .. => true | _ => false
  let over := personal.any (fun i => i.years.any (fun year => year.intangibleCents > 20000000))
  let avoiding := personal.any (·.avoidanceMainPurpose)
  let days := (personal.map (·.longestUninterruptedDays)).getD 0
  let visits := personal.any (fun i => i.years.all (fun year => year.returnDays ≤ 45))
  let executive := match x.post with | .executive .. => true | _ => false
  [taxLine (result.any (fun r => r.resident == some true)) "Resident in this interval." ++
     taxLine (result.any (fun r => r.resident == some false)) "Nonresident under §17014. Check the rebuttable §17016 presumption." ++
     missingEstimate (result.isNone || result == some .review) "Check the dates, purpose, domicile and any conflict between office and contract.",
   taxLine (result == some .nontemporaryHere) "Present for a nontemporary purpose.",
   taxLine (x.domiciled && (result == some .continues || inOffice)) "Domiciliary temporarily away.",
   taxLine inOffice "Temporary absence attributed to the qualifying federal post of self or spouse.",
   taxLine (inOffice && x.post == .electedUS) "Elected U.S. office.",
   taxLine (inOffice && x.post == .legislativeStaffOfUSElected) "Staff of elected U.S. legislator.",
   taxLine (inOffice && executive) "Eligible presidential appointment subject to Senate confirmation and at pleasure.",
   taxLine (x.residentAtDeparture && (result == some .continues || inOffice)) "Residence continues.",
   taxUnless (valid && employed && x.domiciled && days ≥ 546 && visits)
       (over || avoiding || Residency.office x) "Nontemporary absence under the employment contract." ++
     taxLine (employed && away) "Safe harbor applies.",
   taxLine (valid && visits) "Disregard short returns in each recorded tax year.",
   taxLine (valid && over) "Own intangible income over the ceiling in a contract year bars this person's safe harbor.",
   taxLine (companion && away) "Accompanying spouse qualifies through the worker and an independent 546-day absence.",
   taxLine (valid && avoiding) "Principal tax-avoidance purpose bars the safe harbor."]

def changedYearRows (x : Assess.YearHere) : List EstimateLine :=
  let r := Assess.partYear x
  let has (here : Bool) := r.isSome && x.periods.any (fun p => Assess.during x.presumption p == some here)
  [taxLine (r == some true) "Part-year resident under Parts 10 and 10.2." ++
    missingEstimate r.isNone "Verify all residency intervals, the annual presumption and full calendar coverage.",
   taxLine (has true) "Resident for part of the year.",
   taxLine (has false) "Nonresident for part of the year."]

def employeeRows (x : DefinitionLaw.Work) : List EstimateLine :=
  let included := DefinitionLaw.includesAgent (x.forPurpose,x.worker)
  let r := DefinitionLaw.status x
  [taxLine (!included && r == some true) "Employee under the applicable labor test." ++
    taxLine (!included && r == some false) "Independent for this purpose under that test." ++
    missingEstimate r.isNone "Resolve the applicable Labor Code test and underlying facts.",
   taxLine included "Include the qualifying agent as an employee for this purpose under IRC §7701(a)(20)."]

structure ChurchBody where
  otherwiseAssociationOfChurches : Bool
  individualMembers : Bool
  individualVotingRights : Bool
  deriving Repr, ToJson, FromJson

def churchConvention (x : ChurchBody) : List EstimateLine :=
  [taxLine (x.otherwiseAssociationOfChurches && (x.individualMembers || x.individualVotingRights))
    "Individual membership or voting rights alone do not disqualify the association.",
   taxLine true "Read the §7701(n) reference to the title as Part 10."]

deriving instance Repr, ToJson, FromJson for Conform.UsePartner, Conform.PartnershipStatus,
  Conform.Rider, Conform.CareCoverage, Conform.Insurance

def registeredPartnerRows (x : Conform.PartnershipStatus) : List EstimateLine :=
  let modern := x.start ≥ 2007 && x.relationship297 && x.inParts10_10point2_10point7_11
  let deemed := Conform.partner x
  let medical := x.provision == .medical105b106a162l162n213aOrDependentThere
  [taxLine (x.start ≥ 2002 && x.individualPart10 && x.relationship297 && !x.former && medical)
     "Use spouse, dependent and family definitions for the five enumerated medical provisions.",
   taxLine (x.start ≥ 2002) "Medical provision in effect.",
   taxUnless modern (!deemed) (if x.former then "Treat as former spouse." else "Treat as spouse."),
   taxLine (modern && !deemed) "Exclude this use of the spouse rule.",
   taxLine (modern && x.provision == .differentEntityClassification10_10point2_11) "Preserve federal entity classification.",
   taxLine (modern && x.provision == .disqualifies401a) "Preserve federal plan qualification.",
   taxLine (modern && x.provision == .disqualifiesTaxFavoredAccount) "Preserve federal account qualification.",
   taxLine (x.start ≥ 2007) "General domestic partnership rule in effect.",
   taxLine x.relationship297 "Relationship within Family Code §297."]

def policyCoverageRows (x : Conform.Insurance) : List EstimateLine :=
  let answer := Conform.stateCoverage x
  let ordinary := match x with | .ordinaryOrEndowment _ => true | .longTerm .. => false
  let (eligible,extra) := answer.getD (false,false)
  [taxLine answer.isSome "Apply the contract tests under Part 10." ++
      missingEstimate answer.isNone "Establish policy terms, actuarial snapshots and history.",
   taxLine (ordinary && eligible) "Life insurance under §7702.",
   taxLine (ordinary && extra) "Modified endowment contract under §7702A.",
   taxLine (!ordinary && eligible) "Qualified long-term care coverage.",
   taxLine (!ordinary) "Disregard the §844 amendments to §7702B." ++
      taxLine (!ordinary && extra) "Treat this life rider separately for §7702B."]

theorem two_residences_required (x : Assess.YearHere) :
    Assess.partYear x = some true ↔ Assess.ChangesStatus x true := Assess.two_portions ..

theorem insurance_agent_purpose :
    DefinitionLaw.status DefinitionLaw.serves = some true ∧
    DefinitionLaw.status {DefinitionLaw.serves with forPurpose := .ordinary} = some false :=
  ⟨DefinitionLaw.purpose_matters.1,DefinitionLaw.purpose_matters.2.1⟩

end TaxLaw.IncomeDeductionsLaw
