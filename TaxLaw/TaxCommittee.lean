import TaxLaw.CampaignAccounts
namespace TaxLaw.AgencyFunds
open SourceReading Procedure Merchants Lean
structure Chamber where
  chosenByOriginalCommittee : Bool
  majorityParty : Nat
  minorityParty : Nat
def halfCommittee (x : Chamber) := x.chosenByOriginalCommittee && x.majorityParty==3 && x.minorityParty==2
structure Seat where
  houseSeat : Bool
  stillOnSelectingCommittee : Bool
  atCongressExpirationReelectedToHouse : Bool
  jointRemainingInSelectingCommitteeDesignate : Bool
  recessDays : Nat
  newPersonOnSelectingCommittee : Bool
  atExpirationWasOnWaysMeansAndReelected : Bool
  successorChosen : Bool
def continued (x : Seat) := x.stillOnSelectingCommittee ||
  (x.houseSeat && x.atCongressExpirationReelectedToHouse)
def temporaryVacancyFill (x : Seat) :=
  x.jointRemainingInSelectingCommitteeDesignate && !x.successorChosen &&
   ((x.recessDays>14 && x.newPersonOnSelectingCommittee) ||
     (x.houseSeat && x.atExpirationWasOnWaysMeansAndReelected))
def composition (q : Chamber × Chamber × Seat × Nat × Bool) :=
  let (finance,waysMeans,m,necessaryDutyExpenses,dcMeetingInSession) := q
  (halfCommittee finance && halfCommittee waysMeans,continued m,temporaryVacancyFill m,
    "Remaining powers intact. Ordinary vacancy filled as originally selected.",
    0,if dcMeetingInSession then 0 else necessaryDutyExpenses)
theorem short_recess (x : Seat) (h : x.recessDays≤14) (s : !x.houseSeat) :
  temporaryVacancyFill x=false := by simp_all [temporaryVacancyFill]; omega
structure Inquiry where
  byCommitteeOrSubcommittee : Bool
  deemedAdvisable : Bool
  officerSigned : Bool
  gaoToExamineIRS : Bool
  chairOrRankingOfCommitteeOrSubcommitteeRequest : Bool
  appropriate : Bool
def powers (q : Inquiry) :=
 let general := q.byCommitteeOrSubcommittee && q.deemedAdvisable
 let review := q.gaoToExamineIRS && !q.chairOrRankingOfCommitteeOrSubcommitteeRequest
 ("Hearings, evidence, attendance, oaths, printing, binding and expenses",general,
    "Subpoena", general && q.officerSigned,review,review && q.appropriate,"Return inspection per 6103(f).")
structure Research where
  committeeOrChief : Bool
  chairOrViceApproved : Bool
  internalTaxAnalysis : Bool
  chiefInvestigatingIRSOnBehalfOfCommitteeAndDeemsNecessary : Bool
def researchAuthority (q : Research) :=
 (q.committeeOrChief && q.chairOrViceApproved && q.internalTaxAnalysis,
  q.chiefInvestigatingIRSOnBehalfOfCommitteeAndDeemsNecessary,
  "Government must furnish on proper request. IRS return data include audit action reports. Reorganization immaterial.")
def created : Article "US:8001" :=
  ⟨Checkoff.shortName "Establish Joint Committee on Taxation."⟩
def serve : Article "US:8002" :=
  ⟨onFacts composition⟩
def elections : Article "US:8003" :=
  ⟨onFacts (fun q : Bool × Bool => (q.1 && q.2, "Elect chairman and vice chairman from among members."))⟩
def staff : Article "US:8004" :=
  ⟨direct (fun exceptionByLaw : Bool => !exceptionByLaw) (fun _ => "Committee may appoint and compensate chief and advisable assistants.")⟩
def paid : Article "US:8005" :=
  ⟨direct (fun q : Nat × Bool => q.2) (fun (cost,_chairOrViceVoucher) =>
    ((cost,2),(cost,2),"Senate and House contingent funds"))⟩
def investigate : Article "US:8021" :=
  ⟨onFacts powers⟩
def duties : Article "US:8022" :=
  ⟨onFacts (fun specificAppropriation : Bool =>
    ("Investigate operation, administration and simplification. Publish proposals. Report to Finance and Ways and Means. Refund duties under 6405.",
      if specificAppropriation then "Overall federal system report each Congress." else "No funded special reporting mandate."))⟩
def requireData : Article "US:8023" :=
  ⟨onFacts researchAuthority⟩
end TaxLaw.AgencyFunds
