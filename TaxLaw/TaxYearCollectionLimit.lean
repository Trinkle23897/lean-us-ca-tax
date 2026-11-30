import TaxLaw.LapseOfStateTaxDebt
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def stateTaxLimitRows (src : String) (q : IncomeCollectionStatus) : Plan Effect :=
  let law := q.today.valid && q.today.stamp ≥ 20060701
  let covered := law && ownTaxLiability q.target
  let ordinary := ordinaryDebtExpiry q
  let first := (applicableAnchors q).bind List.head?
  let valid := covered && first.isSome
  let court := covered && courtKeepsDebt q
  let expired := collectionLimitLapsed q
  let stays := (relevantStays q).filter (fun x => !(taxCollectionStops q.today x.cause).isEmpty)
  let stayed (kind : CollectionSuspension → Bool) := valid && stays.any (fun s => kind s.cause)
  let inTime := valid && !expired
  let rows := if src == "19114" then
    [[clause inTime False (Effect.instruction "The underlying collection period also governs assessment and collection of Article 6 interest. Apply any separate enforcement stays."),
      clause (inTime && !personalStayToday q) False (.cents q.article6InterestOnTargetTaxCents),
      clause (inTime && personalStayToday q) False (.instruction "A current enforcement stay applies to this person."),
      clause expired False (.instruction "The underlying collection period has expired. No further interest assessment or collection."),
      clause (!valid) False (.review "Establish the collection period applicable to this underlying tax.")]]
    else [
     [clause covered False (limitEffect ordinary),
      clause expired False (.instruction "Abate this liability by lapse of time. Release, withdraw or terminate existing collection and bar any later administrative or civil collection."),
      clause (expired && q.receivedTodayCents > 0) False (.instruction "Treat the amount received in violation as a Chapter 6 Article 1 overpayment eligible for credit or refund."),
      clause (expired && q.receivedTodayCents > 0) False (.cents q.receivedTodayCents)],
     directRow court "A timely civil action or probate claim keeps collection open until satisfaction or unenforceability under civil judgment law.",
     directRow covered "Identify the underlying liability and applicable taxable year.",
     directRow covered "Include related additions, interest, penalties, fees and other amounts of a Part 10, 11 or 10.2 liability.",
     [clause valid False (.deadline (first.getD q.today)),
      clause (valid && q.target.taxableYear.isSome && !q.target.penalty19777_5) False
         (.instruction "Measure twenty years from the latest qualifying §19221 date for this tax year."),
      clause (valid && (q.target.penalty19777_5 || q.target.taxableYear.isNone)) False
         (.instruction "Keep this due-and-payable date separate from the ordinary tax-year clock.")],
     directRow (law && !ownTaxLiability q.target)
       "This obligation has a different collection authority. Article 5.5, Article 7, other deemed delinquencies and §19722 restitution have their own rules.",
     directRow (valid && !stays.isEmpty) "Suspend the clock for applicable periods, counting overlap once.",
     directRow (stayed (fun p => match p with | .bankruptcy _ => true | _ => false))
       "Include the bankruptcy collection prohibition and six additional months.",
     directRow (stayed (fun p => match p with | .installment _ => true | _ => false))
       "Include the §19008(d) installment restriction period.",
     directRow (stayed (fun p => match p with | .combat18571 _ | .disasterOrAttack18572 _ => true | _ => false))
       "Include statutory §18571 or §18572 postponement.",
     directRow (stayed (fun p => match p with | .otherLaw .. => true | _ => false))
       "Include any other legally suspended, postponed or extended collection period.",
     directRow (valid && q.jointAndSeveral && !stays.isEmpty) "Apply the clock suspension to both jointly and severally liable parties.",
     directRow law "Apply from July 1, 2006 regardless of the date the amount became due and payable."]
  ⟨src,rows⟩

def separatelyDue (day : Date) : CollectibleAssessment :=
  ⟨.own,{stayedProperty with basis := .other,assessmentFinal := some day,stay362 := false},some 2004,false⟩
def oldStateDebt : IncomeCollectionStatus :=
  ⟨⟨2025,6,1⟩,separatelyDue ⟨2005,5,31⟩,[],true,[],[],321,123⟩
theorem latest_liability_and_no_revival :
    let q := oldStateDebt
    let later := separatelyDue ⟨2008,10,3⟩
    !collectionLimitLapsed {q with today := ⟨2025,5,31⟩} ∧
    collectionLimitLapsed q ∧
    ordinaryDebtExpiry {q with otherDebtsOfTaxpayer := [later]} = some (.finite ⟨2028,10,3⟩) ∧
    collectionLimitLapsed {q with otherDebtsOfTaxpayer := [{later with penalty19777_5 := true}]} ∧
    collectionLimitLapsed {q with otherDebtsOfTaxpayer := [separatelyDue q.today]} ∧
    claimAt (decidePlan (stateTaxLimitRows "19255" q)) 0 3 = some (.enacted (.cents 321)) :=
    by decide +kernel
def pendingProbate : IncomeCollectionStatus :=
  {oldStateDebt with actionsOnTarget := [⟨.probateClaim ⟨2020,2,1⟩,none,none⟩]}
theorem probate_extends_both_periods :
    let q := pendingProbate
    let c := JudgmentExtension.mk (.probateClaim ⟨2020,2,1⟩) none (some q.today)
    !collectionLimitLapsed q ∧
    claimAt (decidePlan (stateTaxLimitRows "19114" q)) 0 1 = some (.enacted (.cents 123)) ∧
    collectionLimitLapsed {q with actionsOnTarget := [c]} := by decide +kernel
theorem joint_stay_and_six_month_tail :
    let period := PendingPeriod.mk ⟨2025,4,10⟩ (some ⟨2025,4,11⟩)
    let s := CollectionStay.mk true (.bankruptcy period)
    let q := {oldStateDebt with stays := [s,s]}
    !personalStayToday q ∧ !collectionLimitLapsed q ∧
    ordinaryDebtExpiry q = ordinaryDebtExpiry {q with stays := [s]} ∧
    collectionLimitLapsed {q with jointAndSeveral := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
