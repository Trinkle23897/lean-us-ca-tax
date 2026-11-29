import TaxLaw.PersonalChecks

namespace TaxLaw.Cases
open Kin Personal TaxCode.Individual California.Examples
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def daughter : Candidate := {
  key := 1, born := ⟨2021,6,1⟩, relation := .sonDaughter, totalSupport := 10000,
  ownSupport := 0, providedByFiler := 6000, testGrossIncome := 0,
  livedTogetherUS := 230, livedTogetherCA := 230, idTimely := .employmentSSN }

def familyFacts (p : Candidate) : HouseholdFacts := {
  headBorn := ⟨1990,8,1⟩, jointSpouseBorn := none, verifiedDomesticFacts := true,
  marital := .unmarried, home := ⟨12000,7700⟩, candidates := [p] }

def derived (f : Filing) (facts : HouseholdFacts) : Input :=
  let elect := if f == .mfs then some false else none
  let ca := {owner.california with claims := {earned := some {
                earned := 24000, compensation := 24000, investments := 0,
                daysInCalifornia := 365, qualifyingChildren := 0 }}}
  {base := {owner with
     california := ca, household := {worker with
       filing := f, head := {age := age facts.headBorn}, wages := 24000},
     federalItemize := elect, californiaItemize := elect}, kin := some facts}

def custodial := derived .hoh (familyFacts {daughter with
  release := some ⟨false,true,10000,365,true⟩})
def released := derived .single (familyFacts {daughter with
  providedByFiler := 4000, livedTogetherUS := 135, livedTogetherCA := 135,
  release := some ⟨true,true,10000,365,true⟩})
def stateID := derived .hoh (familyFacts {daughter with idTimely := .itin})
def apartEIC := derived .mfs {familyFacts daughter with
  marital := .married, apart := .lastSixMonths, home := ⟨12000,5000⟩}
def parentElsewhere := derived .hoh {familyFacts {daughter with
    born := ⟨1950,2,20⟩, relation := .ownParent, livedTogetherUS := 0,
    livedTogetherCA := 0, testGrossIncome := 5199} with
  home := ⟨8000,1000⟩, parentHomeAllYear := some (1,⟨7000,4550⟩)}
def survivor := derived .qss {familyFacts {daughter with
  livedTogetherUS := 365, livedTogetherCA := 365} with
  marital := .widowedNotRemarried 2024 true}
def sameAge := derived .hoh {familyFacts {daughter with
  born := ⟨2005,9,2⟩, studentMonths := 5, relation := .sibling} with headBorn := ⟨2005,3,1⟩}
def contested := derived .hoh {familyFacts {daughter with
  priorityRule := .parentAgainstParent 230 230 23500} with agiForCompetition := some 24000}

/-- Full-return counterpart of TaxCode.Individual.D.form_exceeds_statute.
    Artificially specified §904 baskets, no §911 election. -/
def twoReadings (choice : ChildPolicy) : Input :=
  { base := {owner with federalItemize := some false, household := {worker with
      wages := 240000, dependents := [{age := 6}, {age := 18}]}},
    elections := {childPolicy := choice},
    foreignCredit := .forms1116 [⟨.general,80000,224250,224250⟩] [⟨.general,80000,240000,240000⟩] }

theorem two_actc_results :
    (result (twoReadings .requireAgreement)).isNone ∧
    (result (twoReadings .upstreamReading)).map (·.federal.line.actc) = some 200 ∧
    (result (twoReadings .schedule8812)).map (·.federal.line.actc) = some 700 := by decide +kernel

def kinCases : List (String × Input) :=
  [("custodial",custodial),("released",released),("child-itin",stateID),("separated-eic",apartEIC),
   ("parent-elsewhere",parentElsewhere),("survivor",survivor),("same-age",sameAge),("contested",contested),
   ("actc-reading",twoReadings .upstreamReading),("actc-form",twoReadings .schedule8812)]

def roles (x : Input) := ((result x).bind (fun t => t.events.kin.bind List.head?)).map
  (fun q => (q.dependent, q.under17 && q.social, q.usEarnedChild, q.caEarnedChild, q.care))

theorem release_roles :
    roles custodial = some (false,false,true,true,true) ∧
    roles released = some (true,true,false,false,false) ∧
    roles stateID = some (true,false,false,true,true) := by decide +kernel

theorem priority_matters :
    roles parentElsewhere = some (true,false,false,false,false) ∧
    roles sameAge = some (true,false,true,true,false) ∧
    roles contested = some (true,true,true,true,true) ∧
    (result {contested with kin := contested.kin.map (fun k => {k with agiForCompetition := some 25000})}).isNone :=
    by decide +kernel

theorem separated_effect :
    (result apartEIC).any (fun t => t.federal.line.eitc > 0) = true ∧
    (result {apartEIC with kin := apartEIC.kin.map (fun k => {k with apart := .noException})}).map
      (·.federal.line.eitc) = some 0 := by decide +kernel

theorem paired_guard :
    (Personal.separatePair apartEIC apartEIC).toOption.isNone := by decide +kernel

end TaxLaw.Cases
