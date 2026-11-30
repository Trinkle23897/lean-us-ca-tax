import TaxLaw.DeficiencySuspensions
import TaxLaw.ChangeAcrossReturnYears
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

-- Apply §19116 to one charge for one item or adjustment. Admissions
-- concern the taxable YEAR. A notice must specifically address this ITEM.
structure AdditionalTaxDocument where
  provided : Date
  signed : Bool
  written : Bool
  additionalForYearCents : Nat
  amendedReturnForThisItem : Bool
  deriving Repr, ToJson, FromJson
structure ItemCommunication where
  sent : Date
  provided : Date
  specificLiabilityForItem : Bool
  specificBasisForItem : Bool
  deriving Repr, ToJson, FromJson
structure DelayExclusions where
  penaltySection : Option Nat
  fraud : Bool
  liabilityOnOriginalReturn : Bool
  criminalPenalty : Bool
  grossMisstatement : Bool
  reportable : Bool
  disclosedUnder6664d2A : Bool
  listed6707Ac : Bool
  abusive19777_2011 : Bool
  taxableIncomeCents : Nat
  ftbShelterContactUnder19777_2004 : Option Date
  deriving Repr, ToJson, FromJson
structure IncomeItemDelay where
  individualPart10 : Bool
  taxYearEnds : Date
  due : Date
  filed : Date
  extendedFiling : Option Date
  filingClosures : Option (List Date)
  asOf : Date
  computedByDurationOfFailure : Bool
  documents : List AdditionalTaxDocument
  notices : List ItemCommunication
  causingFederalChange : Option AdjustmentNotice
  exclusions : DelayExclusions
  calendarExtensionDays : Nat
  deriving Repr, ToJson, FromJson
def returnForSuspension (q : IncomeItemDelay) :=
  q.individualPart10 && q.taxYearEnds.stamp > 19991010 && q.filed.stamp ≤ q.asOf.stamp &&
    (withClosures (q.extendedFiling.getD q.due) q.filingClosures).any (fun d => q.filed.stamp ≤ d.stamp)
def additionalForYear (d : AdditionalTaxDocument) :=
  d.signed && d.written && d.additionalForYearCents > 0
-- A self-assessed increase on an amended return also serves as notice
-- for that item under FTB Notice 2005-4 and MAP 12.9.
def specificNotice (q : IncomeItemDelay) : Option ItemCommunication :=
  let self := (q.documents.filter (fun d => additionalForYear d && d.amendedReturnForThisItem &&
     d.provided.stamp ≥ q.filed.stamp)).map (fun d => ItemCommunication.mk d.provided d.provided true true)
  let first := fun (best : Option ItemCommunication) (n : ItemCommunication) =>
    if n.provided.stamp ≤ q.asOf.stamp && n.specificLiabilityForItem && n.specificBasisForItem &&
       best.all (fun b => n.provided.stamp < b.provided.stamp) then some n else best
  (q.notices ++ self).foldl first none
def providedBy (q : IncomeItemDelay) := ((specificNotice q).map (·.provided)).getD q.asOf
def noticeSentBy (q : IncomeItemDelay) := ((specificNotice q).map (·.sent)).getD q.asOf
def lastAdditionalTax (q : IncomeItemDelay) :=
  let last := providedBy q
  q.documents.foldl (fun prior d =>
    if additionalForYear d && 20110101 ≤ d.provided.stamp && d.provided.stamp ≤ last.stamp
    then Remedy.laterDate prior d.provided else prior) q.filed
def ordinaryItemMonths (q : IncomeItemDelay) :=
  if 20110101 < (providedBy q).stamp then 36 else 18
def correctionForDelay (q : IncomeItemDelay) :=
  q.causingFederalChange.filter (fun c =>
    c.effective.stamp ≤ q.asOf.stamp && authorityChange c && changeToReport c)
def usableDelay (q : IncomeItemDelay) :=
  [q.due,q.filed,q.asOf,q.taxYearEnds].all Date.valid && q.due.stamp ≥ q.taxYearEnds.stamp &&
    q.extendedFiling.all (fun d => d.valid && d.stamp ≥ q.due.stamp) &&
    (withClosures (q.extendedFiling.getD q.due) q.filingClosures).isSome &&
    q.exclusions.ftbShelterContactUnder19777_2004.all Date.valid &&
    q.documents.all (fun d => d.provided.valid) &&
    q.notices.all (fun n => n.sent.valid && n.provided.valid && n.sent.stamp ≤ n.provided.stamp) &&
    q.causingFederalChange.all (fun c => c.individualPart10 == q.individualPart10 && c.effective.valid &&
      c.holidayClosures.all Date.valid && c.firstAdequateNoticeByTaxpayer.all Date.valid &&
      c.firstAdequateNoticeByIRS.all Date.valid)
def delayStartAndMonths (q : IncomeItemDelay) : Option (Date × Nat) := do
  guard (usableDelay q)
  match correctionForDelay q with
  | none => return (Remedy.laterDate (lastAdditionalTax q) q.due,ordinaryItemMonths q)
  | some c =>
    let report ← firstEffectiveReport c
    guard (report.stamp ≤ q.asOf.stamp)
    let six ← sixMonthEnd c
    return (report,if report.stamp ≤ six.stamp then 12 else 24)
def lastItemNoticeDay (q : IncomeItemDelay) :=
  (delayStartAndMonths q).map (fun (start,len) => plusDays q.calendarExtensionDays (Procedure.months start len))
def reportableExcluded (x : DelayExclusions) :=
  (x.reportable && !x.disclosedUnder6664d2A) || x.listed6707Ac
def applies2012 (q : IncomeItemDelay) :=
  (providedBy q).stamp ≥ 20120101 ||
    q.documents.any (fun d => d.amendedReturnForThisItem && d.provided.stamp ≥ 20120101 &&
       d.provided.stamp ≤ q.asOf.stamp)
def shelterDelayBar (q : IncomeItemDelay) :=
  (noticeSentBy q).stamp > 20040101 && q.exclusions.taxableIncomeCents > 20000000 &&
    q.exclusions.ftbShelterContactUnder19777_2004.any (fun d => d.stamp ≤ q.asOf.stamp)
def excludedDelayCharge (q : IncomeItemDelay) :=
  let x := q.exclusions
  x.penaltySection == some 19131 || x.penaltySection == some 19132 ||
    x.fraud || x.liabilityOnOriginalReturn || x.criminalPenalty ||
    ((noticeSentBy q).stamp > 20050101 && (x.grossMisstatement || reportableExcluded x)) ||
    (applies2012 q && x.abusive19777_2011)
def earlierDelayLaw (q : IncomeItemDelay) :=
  (noticeSentBy q).stamp ≤ 20050101 &&
    (q.exclusions.grossMisstatement || q.exclusions.reportable || q.exclusions.listed6707Ac)
def canSuspendDelay (q : IncomeItemDelay) :=
  returnForSuspension q && q.computedByDurationOfFailure && !excludedDelayCharge q && !shelterDelayBar q
-- MAP 12.9 treats the anniversary itself as the last notification day.
-- An item with no specific notice remains open, evaluated as of q.asOf.
def delayedChargePeriod (q : IncomeItemDelay) : Option PendingPeriod := do
  guard (canSuspendDelay q && !earlierDelayLaw q)
  let last ← lastItemNoticeDay q
  guard (last.stamp < (providedBy q).stamp)
  return ⟨plusDays 1 last,(specificNotice q).map (fun n => plusDays 15 n.provided)⟩
def delayNeedsReview (q : IncomeItemDelay) :=
  !usableDelay q || (canSuspendDelay q && (earlierDelayLaw q || (lastItemNoticeDay q).isNone))
def incomeDelayRows (src : String) (q : IncomeItemDelay) : Plan Effect :=
  let x := q.exclusions
  let federal := (correctionForDelay q).isSome
  let clock := delayStartAndMonths q
  let last := lastItemNoticeDay q
  let gap := delayedChargePeriod q
  let start := lastAdditionalTax q
  let current := (noticeSentBy q).stamp > 20050101
  let use := returnForSuspension q && q.computedByDurationOfFailure
  let ordinary := !federal && use && clock.isSome
  let freeze (which : Bool) :=
    let first := gap.map (·.first)
    let through := gap.bind (·.last)
    [clause (which && first.isSome) False (Effect.deadline (first.getD q.due)),
     clause (which && through.isSome) False (.deadline (through.getD q.asOf)),
     clause (which && gap.isSome && through.isNone) False
       (.instruction "The accrual stop remains open as of the evaluation date. Recheck on specific notice.")]
  let reporting (months : Nat) :=
    let uses := use && federal && clock.any (fun (_,n) => n == months)
    [clause uses False (Effect.deadline ((clock.map Prod.fst).getD q.filed)),
     clause uses False (.deadline (last.getD q.due))]
  ⟨src,[
    [clause gap.isSome False (.instruction "Suspend time-dependent interest, penalties, additions and additional amounts allocable to this item's suspension period."),
     clause (delayNeedsReview q) False (.review "Check chronology, the applicable prior exclusions and the effective §18622 report for this item.")],
    directRow use "Measure the notification and suspension periods.",
    [clause ordinary False (.deadline (last.getD q.due))],
    [clause (ordinary && q.due.stamp ≤ start.stamp) False (.deadline start)],
    [clause (ordinary && start.stamp < q.due.stamp) False (.deadline q.due)],
    freeze (!federal),
    directRow (ordinary && start.stamp > q.filed.stamp)
      "Use the last signed writing admitting additional tax for this year as the filing date.",
    directRow true "Evaluate each item or adjustment separately.",
    directRow (excludedDelayCharge q) "A subdivision (d) exclusion prevents suspension.",
    directRow (x.penaltySection == some 19131) "Exclude the failure-to-file penalty.",
    directRow (x.penaltySection == some 19132) "Exclude the failure-to-pay penalty.",
    directRow x.fraud "Exclude charges involving fraud.",
    directRow x.liabilityOnOriginalReturn "Exclude a charge on liability already shown on the return.",
    directRow x.criminalPenalty "Exclude the criminal penalty.",
    directRow (current && x.grossMisstatement) "Exclude the gross misstatement.",
    directRow (current && reportableExcluded x) "Exclude the reportable transaction lacking §6664(d)(2)(A) disclosure or any listed transaction.",
    directRow (applies2012 q && x.abusive19777_2011) "Exclude the §19777 abusive avoidance transaction.",
    directRow federal "Apply the separate notice period for this required §18622(a) federal change.",
    directRow (federal && clock.isSome) "Use the first sufficient report from the taxpayer or IRS.",
    reporting 12,
    reporting 24,
    freeze federal,
    directRow (shelterDelayBar q) "Exclude this contacted taxpayer with taxable income above $200,000.",
    directRow (q.taxYearEnds.stamp > 19991010) "Taxable year within the applicability period.",
    directRow current "Apply Chapter 691 of 2005 to this notice.",
    [clause (ordinary && ordinaryItemMonths q == 36) False (.instruction "Use 36 months."),
     clause (ordinary && ordinaryItemMonths q == 18) False (.instruction "Use the prior 18 months.")],
    directRow (ordinary && start.stamp > q.filed.stamp) "The substituted document was provided on or after January 1, 2011.",
    directRow (applies2012 q) "Apply subdivision (d)(8) to notices provided or amended returns filed from January 1, 2012."]⟩

def map12Suspension : IncomeItemDelay :=
  ⟨true,⟨2010,12,31⟩,⟨2011,4,15⟩,⟨2011,4,15⟩,none,none,⟨2014,9,1⟩,true,[],
    [⟨⟨2012,1,2⟩,⟨2012,1,4⟩,true,false⟩,⟨⟨2014,8,15⟩,⟨2014,8,15⟩,true,true⟩],none,
    ⟨none,false,false,false,false,false,false,false,false,20000000,some ⟨2013,1,2⟩⟩,0⟩
theorem item_notice_and_strict_income_boundary :
    let q := map12Suspension
    (delayedChargePeriod q).map (·.first) = some ⟨2014,4,16⟩ ∧
    (delayedChargePeriod q).bind (·.last) = some ⟨2014,8,30⟩ ∧
    (delayedChargePeriod {q with exclusions := {q.exclusions with taxableIncomeCents := 20000001}}).isNone ∧
    (delayedChargePeriod {q with documents := [⟨⟨2012,2,1⟩,true,true,1,false⟩]}).isNone ∧
    (delayedChargePeriod {q with documents := [⟨⟨2012,2,1⟩,false,true,1,false⟩]}).isSome :=
    by decide +kernel
theorem item_reporting_split :
    let q := {map12Suspension with
      notices := [],asOf := ⟨2031,1,1⟩,
      causingFederalChange := some exampleCorrection}
    let late := {exampleCorrection with firstAdequateNoticeByIRS := none}
    (delayedChargePeriod q).map (·.first) = some ⟨2029,4,13⟩ ∧
    (delayedChargePeriod {q with causingFederalChange := some late}).map (·.first) =
      some ⟨2030,4,14⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
