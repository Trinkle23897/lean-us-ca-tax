import TaxLaw.VisitingScholar
namespace TaxLaw.International
open Lean SourceReading
open California (Date)

inductive LossOfStatus where
  | citizen (renounced volunteered approvedCertificate courtCancelled : Option Date)
  | noncitizen (lostOrTreatyEffective : Date) (lprInLast15 exemptByTreaty : Nat)
  deriving Repr, ToJson, FromJson
def eventDates : LossOfStatus → List Date
  | .citizen renounced statement cert court =>
    (if cert.isSome then renounced.toList++statement.toList else []) ++ cert.toList++court.toList
  | .noncitizen date total omitN => if total-omitN ≥ 8 then [date] else []
def earlier (a b : Date) := if a.stamp ≤ b.stamp then a else b
def expatriation (x : LossOfStatus) : Option Date :=
  match eventDates x with
  | [] => none
  | d::ds => some (ds.foldl earlier d)
def validLoss : LossOfStatus → Bool
  | .citizen a b cert court =>
    ((a.toList++b.toList++cert.toList++court.toList).all Date.valid) &&
     cert.all (fun d => (a.toList++b.toList).all (fun m => m.stamp ≤ d.stamp))
  | .noncitizen d n treaty => d.valid && n ≤ 15 && treaty ≤ n

structure ExitTest where
  how : LossOfStatus
  netTaxPrecedingFive : List Nat
  netWorth : Int
  certifiedComplianceAndEvidence : Bool
  dualBirthContinuesAndTaxedThere : Bool
  residentSPTYearsInLast15 : Nat
  before18Years6Months : Bool
  residentSPTYearsBeforeLoss : Nat
  deriving Repr, ToJson, FromJson

-- Strict five-year *average* versus inclusive balance sheet limit.
def moneyTests (x : ExitTest) :=
  x.netTaxPrecedingFive.sum > 5*206000 || x.netWorth ≥ 2000000
def carveout (x : ExitTest) :=
  match x.how with
  | .noncitizen .. => false
  | .citizen .. => (x.dualBirthContinuesAndTaxedThere && x.residentSPTYearsInLast15 ≤ 10) ||
       (x.before18Years6Months && x.residentSPTYearsBeforeLoss ≤ 10)
def exited25 (x : ExitTest) := (expatriation x.how).any (fun d => d.year == 2025)
def covered25 (x : ExitTest) :=
  exited25 x && (!x.certifiedComplianceAndEvidence || (moneyTests x && !carveout x))
def validExit (x : ExitTest) :=
  validLoss x.how && x.netTaxPrecedingFive.length == 5 && x.residentSPTYearsInLast15 ≤ 15
def exitYear : Article "US:877" :=
  ⟨direct validExit (fun x =>
     (expatriation x.how, moneyTests x,!x.certifiedComplianceAndEvidence,
      (expatriation x.how).any (fun d => d.stamp < 20080617)))⟩
theorem certifications_matter (x : ExitTest) (e : exited25 x) (h : carveout x) :
    covered25 x = true ↔ x.certifiedComplianceAndEvidence = false := by
  simp [covered25,e,h]
theorem eighth_year (y : Date) (n t : Nat) :
    expatriation (.noncitizen y n t) = some y ↔ 8+t ≤ n := by
  by_cases h : 8+t ≤ n
  · simp [expatriation,eventDates,show 8 ≤ n-t by omega,h]
  · simp [expatriation,eventDates,show ¬8 ≤ n-t by omega,h]

structure Statement8854 where
  dueForYear : Bool
  timelyAccurateComplete : Bool
  reasonableCauseWithoutWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def failure8854 (x : Statement8854) :=
  if x.dueForYear && !x.timelyAccurateComplete && !x.reasonableCauseWithoutWillfulNeglect
  then 10000 else 0
def annualLossReport : Article "US:6039G" :=
  ⟨direct Statement8854.dueForYear (fun x =>
      (["TIN","foreignMail","residence","citizenship","assetsLiabilitiesIncome","actualDays","otherPrescribed"],
        failure8854 x))⟩

-- A period beginning after expatriation in which the person is again
-- subject as a US citizen/resident turns off ONLY (d)(1), (f), §2801.
def coveredPeriod (q : ExitTest) (subsequentResidence : Bool) :=
  covered25 q && !subsequentResidence
def citizenLoss (dual certified : Bool) : ExitTest :=
  ⟨.citizen (some ⟨2025,6,3⟩) none (some ⟨2025,8,3⟩) none,
   [180000,240000,220000,200000,190000],2000000,certified,dual,10,false,10⟩
end TaxLaw.International
