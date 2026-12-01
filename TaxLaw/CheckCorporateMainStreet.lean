import TaxLaw.TwoMainStreetRounds
import TaxLaw.CheckCorporateFilmCarryDates

namespace TaxLaw.CheckCorporate.MainStreet
open Lean StatutoryCheck
open California (Date)
open StateCreditLaw (ComparativeReceipts comparable twentyBelow compare_books Posting post)
open Incentives (grant)

inductive Prior where
  | absent
  | income (reservedDollars : Nat)
  | sales (allocatedDollars : Nat)
  deriving Repr, ToJson, FromJson

def offset : Prior → Nat
  | .absent => 0
  | .income reserved | .sales reserved => reserved

/-- Each verified period mean is in thousandths of a full-time equivalent.
    One unit of growth therefore earns one dollar before the limits. -/
inductive Employment where
  | first (allEmployeesDec2019 q2Receipts19 q2Receipts20 aprJun20 julNov20 : Nat)
  | second (qualifiedDec2020 : Nat) (books : ComparativeReceipts)
      (aprJun20 jul20Jun21 aprJun21 : Nat) (prior : Prior)
  deriving Repr, ToJson, FromJson

def second : Employment → Bool
  | .first .. => false
  | .second .. => true

def qualifies : Employment → Bool
  | .first n a b _ _ => n ≤ 100 && a > 0 && 2*b ≤ a
  | .second n books .. =>
      let (a,b) := comparable books
      n ≤ 500 && a > 0 && 5*b ≤ 4*a

def Small : Employment → Prop
  | .first n a b _ _ => n < 101 ∧ 0 < a ∧ a ≥ 2*b
  | .second n books .. => n < 501 ∧ twentyBelow books

theorem meets_decline (e : Employment) : qualifies e ↔ Small e := by
  cases e <;> simp [qualifies,Small,←compare_books] <;> omega

def face : Employment → Nat
  | .first _ _ _ base later => min 100000 (later-base)
  | .second _ _ base year spring prior => min 150000 (min year spring - base) - offset prior

def Authorized (e : Employment) (reservation amount : Nat) :=
  match e with
  | .first _ _ _ b v => amount = min (v-b) (min 100000 reservation)
  | .second _ _ b y s p =>
      let old := match p with
        | .absent => 0
        | .income reserved => reserved
        | .sales allocated => allocated
      amount = min (min (y-b-old) (s-b-old)) (min (150000-old) reservation)

theorem amount_after_first (e : Employment) (ceiling v : Nat) :
    min (face e) ceiling = v ↔ Authorized e ceiling v := by
  cases e <;> simp only [face,Authorized,offset] <;> omega

structure Employer where
  earnedYearStarted : Date
  originalApplication : Date
  finalReservationDollars : Nat
  combinedReportRequiredOrAuthorized : Bool
  employment : Employment
  deriving Repr, ToJson, FromJson

def eligible (q : Employer) :=
  let d := q.originalApplication.stamp
  let window := if second q.employment then q.earnedYearStarted.year == 2021 && 20211101 ≤ d && d ≤ 20211130
    else q.earnedYearStarted.year == 2020 && 20201201 ≤ d && d ≤ 20210115
  window && q.finalReservationDollars > 0 && !q.combinedReportRequiredOrAuthorized && qualifies q.employment

def Eligible (q : Employer) :=
  let d := q.originalApplication.stamp
  (if second q.employment then q.earnedYearStarted.year = 2021 ∧ d ≥ 20211101 ∧ d ≤ 20211130
   else q.earnedYearStarted.year = 2020 ∧ d ≥ 20201201 ∧ d < 20210116) ∧
  q.finalReservationDollars ≠ 0 ∧ ¬ q.combinedReportRequiredOrAuthorized ∧ Small q.employment

theorem opens_only_in_original_year (q : Employer) :
    eligible q ↔ Eligible q := by
  simp only [eligible,Eligible,←meets_decline]
  cases second q.employment <;> simp <;> grind

theorem no_2025_origin (q : Employer) (h : q.earnedYearStarted.year = 2025) :
    eligible q = false := by simp [eligible,h]

structure Income where
  extraShortTaxYears : Nat
  earlierCapExtensions : Nat
  taxAvailableBeforeBusinessCap : Nat
  otherChargesAgainstFiveMillion : Nat
  filed3870OnOriginalTimelyReturnForAllBlockedCredits : Bool
  deriving Repr, ToJson, FromJson

structure Balance where
  deniedOnlyByFiveMillion : Nat
  refundablePool3870 : Nat
  lastSucceedingTaxYear : Nat
  ordinaryPosting : Posting
  deriving Repr, ToJson, DecidableEq

def age (later : Bool) (i : Income) :=
  (if later then 4 else 5) + i.extraShortTaxYears

def income (later : Bool) (i : Income) (unused : Nat) : Balance :=
  let old := 5 + i.earlierCapExtensions
  let available := if age later i ≤ old then min unused i.taxAvailableBeforeBusinessCap else 0
  let room := 5000000 - i.otherChargesAgainstFiveMillion
  let denied := available - room
  let last := old + (if denied > 0 then 1 else 0)
  let converted := if i.filed3870OnOriginalTimelyReturnForAllBlockedCredits then denied else 0
  ⟨denied, converted, last, post (grant (unused-converted) (some last)) (min room available) (age later i)⟩

def IncomeLaw (later : Bool) (i : Income) (unused : Nat) (b : Balance) :=
  let old := 5 + i.earlierCapExtensions
  let possible := if age later i ≤ old then min unused i.taxAvailableBeforeBusinessCap else 0
  let use := min (5000000 - i.otherChargesAgainstFiveMillion) possible
  b.deniedOnlyByFiveMillion + use = possible ∧
  b.refundablePool3870 = (if i.filed3870OnOriginalTimelyReturnForAllBlockedCredits then b.deniedOnlyByFiveMillion else 0) ∧
  b.lastSucceedingTaxYear = old + (if b.deniedOnlyByFiveMillion > 0 then 1 else 0) ∧
  FilmDates.Posts (unused-b.refundablePool3870) use b.lastSucceedingTaxYear (age later i) b.ordinaryPosting

theorem income_posting (later : Bool) (i : Income) (unused : Nat) (b : Balance) :
    income later i unused = b ↔ IncomeLaw later i unused b := by
  have excessive (d r p : Nat) : d + min r p = p ↔ d = p - r := by omega
  simp only [IncomeLaw, excessive, ← FilmDates.post_balance]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  · cases b
    dsimp only
    rintro ⟨d,c,l,posting⟩
    simp only [income,Balance.mk.injEq]
    refine ⟨d.symm,?_,?_,?_⟩
    · rw [←d]; exact c.symm
    · rw [←d]; exact l.symm
    · rw [←d, ←c, ←l]; exact posting

theorem income_preserves_each_dollar (later : Bool) (i : Income) (unused : Nat) :
    let v := income later i unused
    v.ordinaryPosting.used + v.ordinaryPosting.carried + v.ordinaryPosting.expired +
      v.refundablePool3870 = unused := by
  obtain ⟨lim, conv, _, eq, _⟩ := (income_posting later i unused _).mp rfl
  dsimp
  grind

inductive Holder where
  | direct
  | sCompany
  | sShareholder (originalK1Dollars : Nat)
  deriving Repr, ToJson, FromJson, DecidableEq

structure Sales where
  periodEnd : Date
  due : Date
  filed : Date
  coveredSalesUseTaxDue : Nat
  deriving Repr, ToJson, FromJson

/-- The final election on the CDTFA record, after any revision under
    §6902.10(e)(6). The computation has no 2025 switch of tax type. -/
inductive Election where
  | income (facts : Income)
  | sales (facts : Sales)
  deriving Repr, ToJson, FromJson

def salesChosen : Election → Bool
  | .sales .. => true
  | .income .. => false

def portion (owner : Holder) (later sales : Bool) (gross : Nat) : Nat :=
  match owner with
  | .direct => gross
  | .sCompany => if later && sales then gross else gross / 3
  | .sShareholder k1 => if sales then 0 else k1

def Share (owner : Holder) (later sales : Bool) (gross v : Nat) : Prop :=
  match owner with
  | .direct => v = gross
  | .sCompany =>
      if sales ∧ later then v = gross else 3*v ≤ gross ∧ gross < 3*(v+1)
  | .sShareholder k1 => (sales → v = 0) ∧ (¬ sales → v = k1)

theorem shares_before_use (owner : Holder) (later sales : Bool) (gross v : Nat) :
    portion owner later sales gross = v ↔ Share owner later sales gross v := by
  cases owner <;> cases later <;> cases sales <;> simp [portion,Share] <;> omega

theorem all_or_third (g : Nat) :
    portion .sCompany true true g = g ∧
    portion .sCompany false true (3*g) = g ∧
    portion (.sShareholder g) true true g = 0 ∧
    portion (.sShareholder g) true false g = g := by simp [portion]

def deadline (later : Bool) := if later then 20270430 else 20260430

/-- Status after processing this return at the later of filing and due date.
    The unused balance at the cutoff is forfeited *after* that day. -/
def sale (later : Bool) (s : Sales) (unused : Nat) : Posting :=
  let used := min unused s.coveredSalesUseTaxDue
  if max s.filed.stamp s.due.stamp > deadline later then ⟨0,0,unused⟩
  else ⟨used, unused-used, 0⟩

def SalesLaw (later : Bool) (s : Sales) (unused : Nat) (v : Posting) :=
  v.used + v.carried + v.expired = unused ∧
  if s.due.stamp ≤ deadline later ∧ s.filed.stamp ≤ deadline later
  then v.used = min s.coveredSalesUseTaxDue unused ∧ v.expired = 0
  else v.expired = unused

theorem due_and_filed (later : Bool) (s : Sales) (unused : Nat) (v : Posting) :
    sale later s unused = v ↔ SalesLaw later s unused v := by
  cases v; simp only [sale,SalesLaw]; split <;> split <;> simp <;> omega

inductive Result where
  | employeeMonth (numerator denominator : Nat)
  | secondPeriodMeans (aprJun20 jul20Jun21 aprJun21 : Nat)
  | wageDeductionReductionInEarnedYear (amount : Nat)
  | authority (mathError : Bool) (taxAssessableUnder19051 : Nat)
      (FTBMayIssueImplementingRulesExemptFromGov11340 mayShareWithCDTFA : Bool)
  | income (code grossEarned employerShareOrOriginalK1 : Nat) (year2025 : Balance)
  | sales (lastFilingDate grossEarned employerShare : Nat) (thisReturn : Posting)
  | noShareholderCredit
  deriving Repr, ToJson, DecidableEq

def result (later : Bool) (owner : Holder) (e : Election) (earned share consumed : Nat) : Result :=
  match e with
  | .income i => .income (if later then 241 else 240) earned share (income later i (share-consumed))
  | .sales s => match owner with
    | .sShareholder .. => .noShareholderCredit
    | _ => .sales (deadline later) earned share (sale later s (share-consumed))

def Disposition (later : Bool) (owner : Holder) (e : Election)
    (earned share consumed : Nat) (v : Result) : Prop :=
  match e with
  | .income i => ∃ balance, IncomeLaw later i (share-consumed) balance ∧
      v = Result.income (if later then 241 else 240) earned share balance
  | .sales s => match owner with
    | .sShareholder .. => v = Result.noShareholderCredit
    | _ => ∃ balance, SalesLaw later s (share-consumed) balance ∧
        v = Result.sales (deadline later) earned share balance

theorem credits_cannot_cross (later : Bool) (owner : Holder) (e : Election)
    (earned share consumed : Nat) (v : Result) :
    result later owner e earned share consumed = v ↔ Disposition later owner e earned share consumed v := by
  cases e <;> cases owner <;> simp [result,Disposition,←income_posting,←due_and_filed,eq_comm]

inductive Continuity where
  | original
  | differentFormAfterReservation (continuedOperations salesCreditTransferred : Bool)
  deriving Repr, ToJson, FromJson

structure Facts where
  employer : Employer
  continuity : Continuity
  holder : Holder
  finalElection : Election
  earlierUseAssignmentOrConversionDollars : Nat
  deriving Repr, ToJson, FromJson

def retained (e : Election) : Continuity → Bool
  | .original => true
  | .differentFormAfterReservation v transfer => v && (!salesChosen e || transfer)

def gross (x : Facts) := min (face x.employer.employment) x.employer.finalReservationDollars

def entitlement (x : Facts) :=
  portion x.holder (second x.employer.employment) (salesChosen x.finalElection) (gross x)

def documentation (co : Bool) (x : Facts) :=
  let later := second x.employer.employment
  let holder := match x.holder with
    | .direct => true
    | .sCompany => co && ((later && salesChosen x.finalElection) || gross x % 3 == 0)
    | .sShareholder k1 => !co && k1 ≤ gross x
  let filing := match x.finalElection with
    | .income i => i.earlierCapExtensions ≤ age later i &&
        i.otherChargesAgainstFiveMillion ≤ 5000000 &&
        !(x.holder == .sCompany && i.filed3870OnOriginalTimelyReturnForAllBlockedCredits)
    | .sales s => s.periodEnd.valid && s.periodEnd.year == 2025 && s.due.valid && s.filed.valid &&
        s.periodEnd.stamp ≤ s.due.stamp && s.periodEnd.stamp ≤ s.filed.stamp
  let form := match x.continuity with
    | .original => true
    | .differentFormAfterReservation .. => later
  x.employer.earnedYearStarted.valid && x.employer.originalApplication.valid &&
    holder && filing && form && x.earlierUseAssignmentOrConversionDollars ≤ entitlement x

def records := "核实税单及日期、此前处分、改制承继及股东份额。S 公司实体的三分之一须为整美元，实体不能选 FTB 3870。"

def run (co : Bool) (x : Facts) :=
  requireFacts (documentation co x) records <|
    assess (eligible x.employer && retained x.finalElection x.continuity) (salesChosen x.finalElection)
      (result (second x.employer.employment) x.holder x.finalElection (gross x) (entitlement x)
        x.earlierUseAssignmentOrConversionDollars)

def Effect (x : Facts) (v : Result) :=
  let e := x.employer.employment
  ∃ award slice,
    Authorized e x.employer.finalReservationDollars award ∧
    Share x.holder (second e) (salesChosen x.finalElection) award slice ∧
    Disposition (second e) x.holder x.finalElection award slice x.earlierUseAssignmentOrConversionDollars v

def Law (co : Bool) (x : Facts) (y : Outcome Result) :=
  Supported (documentation co x) records
    (Determination (Eligible x.employer ∧ retained x.finalElection x.continuity) (salesChosen x.finalElection) (Effect x) y) y

theorem accounts_agree (co : Bool) (x : Facts) (y : Outcome Result) : run co x = y ↔ Law co x y := by
  apply supported Iff.rfl
  apply determines _ Iff.rfl
  · intro v
    simp [Effect, gross, entitlement, ←amount_after_first, ←shares_before_use, ←credits_cannot_cross]
  · simp [opens_only_in_original_year]

inductive Job where
  | hourly (hours : Nat)
  | salary (calendarDays timeBaseInBasisPoints : Nat)
  deriving Repr, ToJson, FromJson

structure Employee where
  wagesSubjectToDivision6Withholding : Bool
  usedForCreditOtherThanMainStreetI : Bool
  work : Job
  deriving Repr, ToJson, FromJson

def classification (e : Employee) : StateCreditLaw.MonthWork :=
  if !e.wagesSubjectToDivision6Withholding || e.usedForCreditOtherThanMainStreetI then
    .noWithholdingOrCompetingCredit
  else match e.work with
    | .hourly h => .hourly h
    | .salary d t => .salary d t

def Pay (e : Employee) (p : Nat × Nat) :=
  if e.wagesSubjectToDivision6Withholding ∧ ¬e.usedForCreditOtherThanMainStreetI
  then match e.work with
    | .hourly h => p = (min 167 h, 167)
    | .salary d b => d ≤ 31 ∧ b ≤ 10000 ∧ p = (b * min (100*d) 3031, 30310000)
  else p = (0,1)

theorem employee_unit (e : Employee) (p : Nat × Nat) :
    StateCreditLaw.monthlyUnits (classification e) = some p ↔ Pay e p := by
  rw [StateCreditLaw.capped_month]
  cases e with
  | mk withhold other job =>
    cases withhold <;> cases other <;> cases job <;> simp [Pay,classification,Nat.mul_comm]

def payDetails := "核实受雇日历天数和全职比例"

def monthly (e : Employee) : Outcome Result :=
  match StateCreditLaw.monthlyUnits (classification e) with
  | some p => .ordinary (.employeeMonth p.1 p.2)
  | none => .needs payDetails

def MonthlyLaw (e : Employee) (y : Outcome Result) :=
  (∃ p, Pay e p ∧ y = .ordinary (.employeeMonth p.1 p.2)) ∨
  (¬(∃ p, Pay e p) ∧ y = .needs payDetails)

theorem monthly_agrees (e : Employee) (y : Outcome Result) : monthly e = y ↔ MonthlyLaw e y := by
  simp only [MonthlyLaw, ←employee_unit,monthly]
  cases StateCreditLaw.monthlyUnits (classification e) <;> simp [eq_comm]

/-- Each monthly sum is expressed over the same positive denominator.
    The spring 2021 quarter is taken from the twelve-month set itself. -/
structure Periods where
  denominator : Nat
  aprJun20 : List Nat
  jul20Jun21 : List Nat
  deriving Repr, ToJson, FromJson

def exactMeans (m : Periods) :=
  m.denominator > 0 && m.aprJun20.length == 3 && m.jul20Jun21.length == 12 &&
  1000*m.aprJun20.sum % (3*m.denominator) == 0 &&
  1000*m.jul20Jun21.sum % (12*m.denominator) == 0 &&
  1000*(m.jul20Jun21.drop 9).sum % (3*m.denominator) == 0

def totalsMissing := "按月提供同一分母的 3 个月和 12 个月 FTE，总体月均值须能精确表示为千分位"

def averages (m : Periods) :=
  requireFacts (exactMeans m) totalsMissing (.ordinary <| Result.secondPeriodMeans
    (1000*m.aprJun20.sum / (3*m.denominator))
    (1000*m.jul20Jun21.sum / (12*m.denominator))
    (1000*(m.jul20Jun21.drop 9).sum / (3*m.denominator)))

def MeanLaw (m : Periods) (y : Outcome Result) :=
  Supported (exactMeans m) totalsMissing
    (∃ b t s, y = .ordinary (.secondPeriodMeans b t s) ∧
      b = 1000*m.aprJun20.sum / (3*m.denominator) ∧
      t = 1000*m.jul20Jun21.sum / (12*m.denominator) ∧
      s = 1000*(m.jul20Jun21.drop 9).sum / (3*m.denominator)) y

theorem periods_agree (m : Periods) (y : Outcome Result) : averages m = y ↔ MeanLaw m y := by
  apply supported Iff.rfl
  constructor
  · rintro rfl
    exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩
  · rintro ⟨b,t,s,h,rfl,rfl,rfl⟩
    exact h.symm

structure Administration where
  deniedBy690210Limit : Bool
  resultingAssessmentDollars : Nat
  disclosureRelatedToOneOfThreeCredits : Bool
  disclosureWithinFederalPermission : Bool
  deriving Repr, ToJson, FromJson

def authority (a : Administration) : Result :=
  .authority a.deniedBy690210Limit
    (if a.deniedBy690210Limit then a.resultingAssessmentDollars else 0)
    true (a.disclosureRelatedToOneOfThreeCredits && a.disclosureWithinFederalPermission)

def AuthorizedStatements (a : Administration) : Result → Prop
  | .authority math tax implementing sharing =>
      (math ↔ a.deniedBy690210Limit) ∧ tax = (if math then a.resultingAssessmentDollars else 0) ∧
      implementing ∧ (sharing ↔ a.disclosureRelatedToOneOfThreeCredits ∧ a.disclosureWithinFederalPermission)
  | _ => False

theorem may_disclose (a : Administration) (v : Result) : authority a = v ↔ AuthorizedStatements a v := by
  cases v <;> simp [authority,AuthorizedStatements]
  grind

inductive Question where
  | carry (facts : Facts)
  | secondMonth (employee : Employee)
  | secondPeriodMeans (months : Periods)
  | secondEmployerWageAdjustment (creditAllowedToEmployer : Nat)
  | administration (facts : Administration)
  deriving Repr, ToJson, FromJson

def compute (co : Bool) : Question → Outcome Result
  | .carry x => run co x
  | .secondMonth e => monthly e
  | .secondPeriodMeans m => averages m
  | .secondEmployerWageAdjustment c => .ordinary (.wageDeductionReductionInEarnedYear c)
  | .administration a => assess true a.deniedBy690210Limit (authority a)

def Statute (co : Bool) (q : Question) (y : Outcome Result) : Prop :=
  match q with
  | .carry x => Law co x y
  | .secondMonth e => MonthlyLaw e y
  | .secondPeriodMeans m => MeanLaw m y
  | .secondEmployerWageAdjustment c => y = .ordinary (.wageDeductionReductionInEarnedYear c)
  | .administration a => Determination True a.deniedBy690210Limit (AuthorizedStatements a) y

theorem agrees (co : Bool) (q : Question) (y : Outcome Result) :
    compute co q = y ↔ Statute co q y := by
  cases q with
  | carry x => exact accounts_agree co x y
  | secondMonth e => exact monthly_agrees e y
  | secondPeriodMeans m => exact periods_agree m y
  | secondEmployerWageAdjustment c => exact eq_comm
  | administration a => exact determines (by simp) Iff.rfl (may_disclose a) y

def candidate (prior : Prior := .income 9000) : Employer :=
  ⟨⟨2021,1,1⟩,⟨2021,11,30⟩,21000,false,
    .second 500 (.calendar 100 80) 20000 50000 59000 prior⟩

def limited : Income := ⟨0,0,7500,4998000,false⟩

def exampleBook (co : Bool) : Facts :=
  ⟨candidate (.income 9000),.original,if co then .sCompany else .direct,.income limited,1000⟩

def regime (co : Bool) := rule (Statute co) (compute co) (agrees co) (.carry (exampleBook co))

theorem second_subtracts_reservation_or_allocation :
    face (candidate (.income 9000)).employment = 21000 ∧
    face (candidate (.sales 3000)).employment = 27000 ∧
    face (.second 20 (.calendar 10 8) 1000 240000 265000 (.income 100000)) = 50000 ∧
    face (.second 20 (.calendar 10 8) 20000 30000 19999 .absent) = 0 := by decide

theorem no_second_one_third_cut :
    run true (exampleBook true) =
      .ordinary (.income 241 21000 7000 ⟨4000,0,6,⟨2000,4000,0⟩⟩) ∧
    run false (exampleBook false) =
      .ordinary (.income 241 21000 21000 ⟨5500,0,6,⟨2000,18000,0⟩⟩) := by decide

theorem five_year_expiry_or_extension :
    let normal := {limited with otherChargesAgainstFiveMillion := 0}
    let elected := {limited with filed3870OnOriginalTimelyReturnForAllBlockedCredits := true}
    income true normal 9000 = ⟨0,0,5,⟨7500,1500,0⟩⟩ ∧
    income false normal 9000 = ⟨0,0,5,⟨7500,0,1500⟩⟩ ∧
    income false limited 9000 = ⟨5500,0,6,⟨2000,7000,0⟩⟩ ∧
    income false elected 9000 = ⟨5500,5500,6,⟨2000,1500,0⟩⟩ ∧
    run true {exampleBook true with finalElection := .income elected} = .needs records := by
      dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide, by decide, rfl⟩

theorem cumulative_dates_and_transfer :
    let s : Sales := ⟨⟨2025,12,31⟩,⟨2026,1,31⟩,⟨2026,5,1⟩,1000⟩
    sale false {s with filed := ⟨2026,4,30⟩} 1200 = ⟨1000,200,0⟩ ∧
    sale false s 1200 = ⟨0,0,1200⟩ ∧
    sale true s 1200 = ⟨1000,200,0⟩ ∧
    sale true {s with due := ⟨2027,5,1⟩} 1200 = ⟨0,0,1200⟩ ∧
    run true {exampleBook true with
        finalElection := .sales s
        continuity := .differentFormAfterReservation true false} = .outside := by decide

theorem jobs_and_short_year :
    monthly ⟨true,false,.hourly 170⟩ = .ordinary (.employeeMonth 167 167) ∧
    monthly ⟨true,true,.hourly 167⟩ = .ordinary (.employeeMonth 0 1) ∧
    qualifies (.second 501 (.calendar 100 80) 0 0 0 .absent) = false ∧
    eligible {candidate .absent with originalApplication := ⟨2021,12,1⟩} = false ∧
    income true {limited with extraShortTaxYears := 2} 9000 = ⟨0,0,5,⟨0,0,9000⟩⟩ := by decide

end TaxLaw.CheckCorporate.MainStreet
