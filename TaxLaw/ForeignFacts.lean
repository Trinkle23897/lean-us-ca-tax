import TaxLaw.BankruptcyExclusion
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Continuing where
  required : Bool
  deadlineElapsedAfterAnyCause : Bool
  unexcusedFailure : Bool
  daysPastActualNoticeAdjustedForCause : Option Nat
  deriving Repr,FromJson,ToJson
def periods (w : Continuing) :=
  (w.daysPastActualNoticeAdjustedForCause.getD 0 - 90 + 29)/30
def active (w : Continuing) := w.required && w.deadlineElapsedAfterAnyCause && w.unexcusedFailure
def computed (starting : Nat) (capOnExtra : Option Nat) (w : Continuing) :=
  let extra := periods w*starting
  if active w then starting + min extra (capOnExtra.getD extra) else 0
theorem no_extra_through (x : Continuing) (t : x.daysPastActualNoticeAdjustedForCause.getD 0 ≤ 90) :
    periods x = 0 := by unfold periods; omega
theorem limit_on_more (start top : Nat) (w : Continuing) :
    computed start (some top) w ≤ start+top := by unfold computed; simp only [Option.getD_some]; split <;> omega
def ordinaryForeign := computed 10000 (some 50000)
def controlBps (vote value : Nat) := decide (max vote value > 5000)
def domesticBps (singleForeignVote singleForeignValue : Nat) := decide (max singleForeignVote singleForeignValue ≥ 2500)
def report6038 : Article "US:6038" := ⟨onFacts ordinaryForeign⟩
def report6679 : Article "US:6679" := ⟨onFacts ordinaryForeign⟩
def domesticA : Article "US:6038A" :=
  ⟨direct (fun r : Nat × Nat × Continuing => domesticBps r.1 r.2.1)
       (fun r => computed 25000 none r.2.2)⟩
def activeC : Article "US:6038C" :=
  ⟨direct (fun engagedAtSomeTime : Bool × Continuing => engagedAtSomeTime.1)
       (fun r => computed 25000 none r.2)⟩
structure Copies where
  taxYear : Nat
  coveredDomesticCorporationOrBank : Bool
  federalControlOrOtherObligation : Bool
  submittedVoluntarilyOrWithin90OfFTB : Bool
  agreesAttachSubsequent : Bool
  valid19191WaiverAmount : Nat
  notice : Continuing
  deriving Repr,ToJson,FromJson
def abroadCopies (x : Copies) :=
  if x.taxYear<1998 || !x.coveredDomesticCorporationOrBank || !x.federalControlOrOtherObligation ||
    (x.submittedVoluntarilyOrWithin90OfFTB && x.agreesAttachSubsequent)
  then 0 else computed 1000 (some 24000) x.notice-x.valid19191WaiverAmount
def stateCopy : Article "CA:19141.2" := ⟨onFacts abroadCopies⟩
theorem attaching (x : Copies) (a : x.agreesAttachSubsequent) (b : x.submittedVoluntarilyOrWithin90OfFTB) :
     abroadCopies x = 0 := by simp [abroadCopies,a,b]
def maintained : Article "CA:19141.6" :=
  ⟨direct (fun r : Nat × Continuing => r.1 ≥ 1996) (fun r => computed 10000 none r.2)⟩
def certification : Article "CA:19141" :=
  ⟨direct (fun q : Nat × Bool => [2204,1771309,6810,8810].contains q.1)
     (fun (certifiedUnder,decertified) => (if [2204,1771309].contains certifiedUnder then 250 else 50,
        !decertified,"Final at assessment. No interest."))⟩
end TaxLaw.Preparers
