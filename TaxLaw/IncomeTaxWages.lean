import TaxLaw.EmploymentContributions
import TaxLaw.EquityRevenue
import TaxLaw.WorkerClass

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

deriving instance Repr, ToJson, FromJson for Payroll.Responsibility

/-- Each amount is a disjoint slice of remuneration. Split a partial
    exclusion such as combat pay or a moving allowance before entering
    it. Enumerated findings include the qualifications in that clause. -/
inductive IncomeWageKind where
  | ordinary | feeOfPublicOfficial | combatExcluded112
  | agriculture (covered3121a : Bool)
  | domesticPrivateOrLocalCollege
  | outsideBusinessCash (quarterCents daysThisQuarter daysLastQuarter : Nat)
  | citizenOrResidentForForeignGovernmentOrInternational
  | serviceOfAlienDesignatedByRegulations
  | citizenExpects911 | citizenSubjectToForeignWithholding
  | citizenInOtherPossession (expectedLocal expectedTotal : Nat)
  | citizenExpectedPuertoRicoResidentAllYear
  | federalWithholdingForCitizenUnderPossessionAgreement
  | ministryOrReligiousOrder
  | deliversNews (age : Nat) (toRedeliveryPoint : Bool)
  | fixedPriceNewsResaleMargin
  | nonbusinessNoncash
  | exempt401aTrust (asStaffAndNotBeneficiary : Bool)
  | annuity403a | expectedSEPExclusion | simple408p | governmental457b
  | peaceCorps (specifiedAllowance5cOr61 : Bool)
  | groupTermLife | expectedDeductibleMoving217
  | noncashTips | cashTips (employerMonthCents : Nat) (statement : Option California.Date)
  | fishingCrew3121b20
  | expected127129134 | expected74c108117132 | selfInsuredReimbursement105h
  | expectedArcher106b | expectedHSA106d | volunteer139b
  | included409a | agriculturalCrewEmployee (covered3121a : Bool) | crewLeaderIndependent
  | serviceReplacement (activeDays : Nat) (otherwiseWages : Bool)
  deriving Repr, ToJson, FromJson

structure WageRemuneration where
  cents : Nat
  deemedDate : California.Date
  treatment : IncomeWageKind
  deriving Repr, ToJson, FromJson

/-- First component locates the applicable §3401 subclause. Second
    component says whether this slice is chapter 24 wages. -/
def incomeWageClass (federalEmployer : Bool) : IncomeWageKind → Nat × Bool
  | .ordinary => (0,true)
  | .feeOfPublicOfficial => (0,false)
  | .combatExcluded112 => (1,false)
  | .agriculture covered => (2,covered)
  | .domesticPrivateOrLocalCollege => (3,false)
  | .outsideBusinessCash amount days last => (4,amount ≥ 5000 && (days ≥ 24 || last ≥ 24))
  | .citizenOrResidentForForeignGovernmentOrInternational => (7,false)
  | .serviceOfAlienDesignatedByRegulations => (8,false)
  | .citizenExpects911 => (11,federalEmployer)
  | .citizenSubjectToForeignWithholding => (12,federalEmployer)
  | .citizenInOtherPossession received total => (13,federalEmployer || 5*received < 4*total)
  | .citizenExpectedPuertoRicoResidentAllYear => (14,federalEmployer)
  | .federalWithholdingForCitizenUnderPossessionAgreement => (15,!federalEmployer)
  | .ministryOrReligiousOrder => (16,false)
  | .deliversNews years again => (17,years ≥ 18 || again)
  | .fixedPriceNewsResaleMargin => (18,false)
  | .nonbusinessNoncash => (19,false)
  | .exempt401aTrust employment => (21,employment)
  | .annuity403a => (22,false)
  | .expectedSEPExclusion => (23,false)
  | .simple408p => (24,false)
  | .governmental457b => (25,false)
  | .peaceCorps includesAllowance => (26,includesAllowance)
  | .groupTermLife => (27,false)
  | .expectedDeductibleMoving217 => (28,false)
  | .noncashTips => (29,false)
  | .cashTips n _ => (30,decide (n ≥ 2000))
  | .fishingCrew3121b20 => (31,false)
  | .expected127129134 => (32,false)
  | .expected74c108117132 => (33,false)
  | .selfInsuredReimbursement105h => (34,false)
  | .expectedArcher106b => (35,false)
  | .expectedHSA106d => (36,false)
  | .volunteer139b => (37,false)
  | .included409a => (38,true)
  | .agriculturalCrewEmployee covered => (46,covered)
  | .crewLeaderIndependent => (46,false)
  | .serviceReplacement days other => (47,days > 30 || other)

def incomePayDay (w : WageRemuneration) :=
  match w.treatment with
  | .cashTips _ statement => statement.getD w.deemedDate
  | _ => w.deemedDate

def wageClassKnown (w : WageRemuneration) :=
  let day := incomePayDay w
  w.deemedDate.valid && day.valid && day.stamp ≥ w.deemedDate.stamp &&
    match w.treatment with
    | .cashTips n _ => w.cents ≤ n
    | .outsideBusinessCash n before after => w.cents ≤ n && before ≤ 92 && after ≤ 92
    | .citizenInOtherPossession n t => t > 0 && n ≤ t
    | _ => true

structure WithholdingWages where
  responsible : Payroll.Responsibility
  federalEmployer : Bool
  /-- Includes public or corporate officers under §3401(c). -/
  employed : Bool
  period : Option PayPeriod
  payments : List WageRemuneration
  qualifiedStock : Option ReceiptsLaw.Frozen := none
  independentExclusionsStatusAndPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson

def equityWageCents (x : WithholdingWages) : Option (Nat × Option Nat) := do
  let some stock := x.qualifiedStock | return (0,none)
  guard (stock.asOf.stamp ≥ 20251231)
  let (n,day) ← ReceiptsLaw.equityEntry stock
  if day.any (fun stamp => stamp/10000 == 2025) then return (100*n,day)
  return (0,none)

def classifiedWages (x : WithholdingWages) : Option (Nat × Nat) := do
  guard (x.independentExclusionsStatusAndPeriodsVerified && x.payments.all wageClassKnown)
  let (stock,_) ← equityWageCents x
  let earnings := x.payments.filter fun w =>
    let (i,paid) := incomeWageClass x.federalEmployer w.treatment
    paid && (incomePayDay w).year == 2025 && (x.employed || i == 46 || i == 47 || i == 38)
  return ((earnings.map (·.cents)).sum,stock)

def chapter24WageRows (x : WithholdingWages) : CreditRows :=
  let result := classifiedWages x
  let ok := result.isSome
  let (base,stock) := result.getD (0,0)
  let paid := x.payments.filter (fun w => (incomePayDay w).year == 2025)
  let part := fun (row : Nat) =>
    paid.filter (fun w => (incomeWageClass x.federalEmployer w.treatment).1 == row)
  let treatment := fun (row : Nat) =>
    let items := part row
    let included := items.filter fun w =>
      (x.employed || row == 46 || row == 47 || row == 38) && (incomeWageClass x.federalEmployer w.treatment).2
    let n := (included.map (·.cents)).sum
    [payInCents (ok && !items.isEmpty) n,
     payInCents (ok && !items.isEmpty) ((items.map (·.cents)).sum-n),
     note (!items.isEmpty) "Chapter 24 wages followed by excluded amount"]
  let r := x.responsible
  let origin := Payroll.employerOf r true
  let controller := Payroll.employerOf r false
  let issue := ((equityWageCents x).bind Prod.snd)
  [[payInCents ok (base+stock),requireReview (!ok) "Verify dates, employer, deferral events and separate excluded or covered portions"]] ++
  [treatment 1,treatment 2,treatment 3,treatment 4,
   [countWhen (!(part 4).isEmpty) 24,note true "Service on separate days in this quarter"],
   [countWhen (!(part 4).isEmpty) 24,note true "Alternatively, service days in the preceding quarter"],
   treatment 7,treatment 8,[note true "Former paragraph (7) repealed"],
   [note (!x.federalEmployer) "Citizen's foreign employment tests outside the federal government"]] ++
  (List.range 9).map (fun n => treatment (n+11)) ++
  [[note true "Employee and beneficiary plan payments"]] ++
  (List.range 18).map (fun n => treatment (n+21)) ++
  [[countWhen x.period.isSome ((x.period.map annualPeriods).getD 0),
    note x.period.isNone "Miscellaneous payroll period"],
   [note x.employed "Employee, including qualifying public and corporate officers"],
   [countWhen ok origin,note ok "Service recipient controls wage classification"],
   [countWhen (ok && r.wagePayerForForeignNontrade.isNone) controller],
   [countWhen (ok && r.wagePayerForForeignNontrade.isSome) controller],
   [note true "Former subsection (e) repealed"],
   [note (!(part 30).isEmpty) "Use statement date, or receipt when unreported",
    countWhen ok (part 30).length],
   treatment 46 ++ [note (!(part 46).isEmpty) "Paying crew leader without written employee designation employs furnished farm workers"],
   treatment 47,
   [countWhen ok (part 47).length],
   [countWhen ok (((part 47).filter (fun w =>
      match w.treatment with | .serviceReplacement d _ => d > 30 | _ => false)).length)],
   [note (!(part 47).isEmpty) "Payment replaces ordinary compensation"],
   [payInCents ok stock,note x.qualifiedStock.isSome "Effective §83(i) election"],
   [countWhen issue.isSome (issue.getD 0)],
   [payInCents ok stock]]

def vestedIncome (early : Bool) : WithholdingWages :=
  ⟨⟨2,1,none⟩,false,true,some .monthly,
    [⟨550000,⟨2025,7,16⟩,.ordinary⟩,⟨150000,⟨2025,7,16⟩,.expected127129134⟩],
    some (ReceiptsLaw.deferral early),true⟩

theorem automatic_equity_wage_inclusion :
    classifiedWages (vestedIncome true) = some (550000,3700000) ∧
    classifiedWages (vestedIncome false) = some (550000,0) ∧
    incomeWageClass false (.agriculturalCrewEmployee true) = (46,true) ∧
    incomeWageClass false .crewLeaderIndependent = (46,false) ∧
    incomeWageClass false (.outsideBusinessCash 5000 23 24) = (4,true) ∧
    incomeWageClass false (.outsideBusinessCash 4999 24 24) = (4,false) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
