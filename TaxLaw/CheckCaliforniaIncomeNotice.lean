import TaxLaw.CheckCaliforniaEffectiveFiled

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

/-- Only the days on which a Title 11 case actually prevents the notice. -/
structure Prohibition where
  firstProhibitedDay : Date
  lastProhibitedDay : Option Date
  deriving Repr, ToJson, FromJson

def finished (p : Prohibition) :=
  p.firstProhibitedDay.valid && p.lastProhibitedDay.any fun d =>
    d.valid && p.firstProhibitedDay.stamp ≤ d.stamp

def orderProhibition (p : Prohibition) : List Prohibition → List Prohibition
  | [] => [p]
  | q::qs => if p.firstProhibitedDay.stamp ≤ q.firstProhibitedDay.stamp then p::q::qs
             else q :: orderProhibition p qs

def chronologically (ps : List Prohibition) := ps.foldr orderProhibition []

def afterStay (p : Prohibition) := civilDay (p.lastProhibitedDay.getD p.firstProhibitedDay) + 61

/-- When a suspension starts after the nominal endpoint, first check whether
    the time to mail is still open under the weekend and holiday rule. -/
def liveAnchor (holidays : List Date) (lo : Nat) (last : Date) : Option Date :=
  if civilDay last < lo then Returns.following last holidays else some last

def pauseBasis (holidays : List Date) (lo : Nat) (last anchor : Date) : Prop :=
  (lo ≤ civilDay last ∧ last = anchor) ∨
  (lo > civilDay last ∧ Returns.following last holidays = some anchor)

theorem liveAnchor_agrees (holidays : List Date) (lo : Nat) (last d : Date) :
    liveAnchor holidays lo last = some d ↔ pauseBasis holidays lo last d := by
  unfold liveAnchor pauseBasis
  split <;> grind

/-- `first` is the first day still available to count. Previously counted
    stays and their sixty-day tails cannot suspend the clock twice. -/
def pausedThrough (holidays : List Date) : List Prohibition → Nat → Date → Option Date
  | [], _, last => Returns.following last holidays
  | p::ps, first, last =>
    let lo := max first (civilDay p.firstProhibitedDay)
    let hi := afterStay p
    (liveAnchor holidays lo last).bind fun anchor =>
      if hi ≤ lo || civilDay anchor < lo then pausedThrough holidays ps first last
      else pausedThrough holidays ps hi (Statute.plusDays (hi-lo) anchor)

def suspendedClock (holidays : List Date) : List Prohibition → Nat → Date → Date → Prop
  | [], _, last, d => Returns.following last holidays = some d
  | p::ps, first, last, d =>
    let lo := max first (civilDay p.firstProhibitedDay)
    ∃ anchor, pauseBasis holidays lo last anchor ∧
      (((lo > civilDay anchor ∨ lo ≥ afterStay p) ∧ suspendedClock holidays ps first last d) ∨
       (lo ≤ civilDay anchor ∧ lo < afterStay p ∧
         ∃ n, n + lo = afterStay p ∧
         suspendedClock holidays ps (afterStay p) (Statute.plusDays n anchor) d))

theorem pausedThrough_agrees (h : List Date) (ps : List Prohibition) (first : Nat) (last d : Date) :
    pausedThrough h ps first last = some d ↔ suspendedClock h ps first last d := by
  induction ps generalizing first last with
  | nil => rfl
  | cons p ps ih =>
    simp only [pausedThrough,suspendedClock,←ih,←liveAnchor_agrees]
    cases a : liveAnchor h (max first (civilDay p.firstProhibitedDay)) last
    · simp
    · rename_i anchor
      simp
      grind

def suspendedAnniversary (x : PeriodRecord) (ps : List Prohibition) (holidays : List Date) : Option Date :=
  pausedThrough holidays (chronologically ps) (civilDay (effectiveFiled x)+1) (ordinaryFour x)

def anniversaryLaw (x : PeriodRecord) (ps : List Prohibition) (holidays : List Date) (d : Date) : Prop :=
  ∃ start, deemedDay x start ∧
    suspendedClock holidays (chronologically ps) (civilDay start+1) (Procedure.months start 48) d

theorem suspendedAnniversary_agrees (x : PeriodRecord) (ps : List Prohibition) (h : List Date) (d : Date) :
    suspendedAnniversary x ps h = some d ↔ anniversaryLaw x ps h d := by
  simp [anniversaryLaw,suspendedAnniversary,ordinaryFour,←pausedThrough_agrees,←effectiveFiled_agrees]

inductive StatementKind where
  | otherWriting | amendedReturn | section18622Report | oral
  deriving Repr, DecidableEq, ToJson, FromJson

structure TaxAdmission where
  document : StatementKind
  signedByTaxpayer : Bool
  sameYearAndTaxUnderPart10Or11 : Bool
  additionalTaxShownOwedCents : Nat
  receivedByFtb : Date
  deriving Repr, ToJson, FromJson

def admission (expiry : Date) (x : TaxAdmission) :=
  x.document == .otherWriting && x.signedByTaxpayer && x.sameYearAndTaxUnderPart10Or11 &&
  x.additionalTaxShownOwedCents > 0 && civilDay x.receivedByFtb ≤ civilDay expiry &&
    civilDay expiry - civilDay x.receivedByFtb < 60

def admittedWithinLast60 (expiry : Date) (x : TaxAdmission) : Prop :=
  x.document = .otherWriting ∧ x.signedByTaxpayer ∧ x.sameYearAndTaxUnderPart10Or11 ∧
    0 < x.additionalTaxShownOwedCents ∧
    civilDay expiry < civilDay x.receivedByFtb + 60 ∧ civilDay expiry ≥ civilDay x.receivedByFtb

theorem admission_agrees (expiry : Date) (x : TaxAdmission) :
    admission expiry x = true ↔ admittedWithinLast60 expiry x := by
  simp [admission,admittedWithinLast60]; grind

def extraExpiry (base : Date) : List TaxAdmission → Date
  | [] => base
  | s::ss =>
    let rest := extraExpiry base ss
    if admission base s then Procedure.later rest (some (Statute.plusDays 60 s.receivedByFtb)) else rest

def extraFloor (base : Date) : List TaxAdmission → Date → Prop
  | [], d => base = d
  | s::ss, d =>
      (¬admittedWithinLast60 base s ∧ extraFloor base ss d) ∨
      (admittedWithinLast60 base s ∧ ∃ floor, extraFloor base ss floor ∧
        laterTerm floor (Statute.plusDays 60 s.receivedByFtb) d)

theorem extraExpiry_agrees (base : Date) (ss : List TaxAdmission) (d : Date) :
    extraExpiry base ss = d ↔ extraFloor base ss d := by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih =>
    simp only [extraExpiry,extraFloor,←ih,←admission_agrees,←laterTerm_agrees]
    cases admission base s <;> simp

inductive WhoseReturn where
  | ownRequiredReturn | incomeItemSource | exempt23772 | noFiledReturn
  deriving Repr, DecidableEq, ToJson, FromJson

structure IncomeCase where
  record : PeriodRecord
  filer : WhoseReturn
  goodFaithBeliefOrganizationExempt : Bool
  laterHeldTaxableForThisYear : Bool
  falseOrFraudulent : Bool
  title11Prohibitions : List Prohibition
  papers : List TaxAdmission
  noticeMailed : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

def returnForLimit (x : IncomeCase) :=
  filingRecord x.record && !x.falseOrFraudulent &&
    (x.filer == .ownRequiredReturn ||
      (x.filer == .exempt23772 && x.goodFaithBeliefOrganizationExempt && x.laterHeldTaxableForThisYear))

def ordinaryTaxpayerLimit (x : IncomeCase) : Prop :=
  x.falseOrFraudulent = false ∧ x.record.kind ≠ .taxPaymentFor19306 ∧ x.record.kind ≠ .other ∧
    (x.filer = .ownRequiredReturn ∨
     (x.filer = .exempt23772 ∧ x.laterHeldTaxableForThisYear ∧ x.goodFaithBeliefOrganizationExempt))

theorem taxpayerLimit_agrees (x : IncomeCase) :
    returnForLimit x = true ↔ ordinaryTaxpayerLimit x := by
  simp [returnForLimit,ordinaryTaxpayerLimit,filingRecord]; grind

def lastServiceDay (x : IncomeCase) : Option Date :=
  suspendedAnniversary x.record x.title11Prohibitions x.holidays

def excessFloor (x : IncomeCase) := (lastServiceDay x).bind fun d =>
  Returns.following (extraExpiry d x.papers) x.holidays

structure IncomeLimit where
  lastOrdinaryNoticeDay : Date
  ordinaryNoticeMailedByLimit : Bool
  absentSuchMailingAnotherExpressPeriodNeededToAssessOrCollect : Bool
  excessAssessmentPeriodCannotExpireBefore : Date
  deriving Repr, DecidableEq, ToJson

def ordinaryNotice (d : Date) (x : IncomeCase) :=
  x.noticeMailed.any (fun mailed => mailed.stamp ≤ d.stamp)

def noticeDetails (x : IncomeCase) (base extra : Date) : IncomeLimit :=
  ⟨base,ordinaryNotice base x,!ordinaryNotice base x,extra⟩

def noticeObligations (x : IncomeCase) (base extra : Date) (r : IncomeLimit) : Prop :=
  let timely := ∃ mailed, x.noticeMailed = some mailed ∧ mailed.stamp ≤ base.stamp
  r.lastOrdinaryNoticeDay = base ∧
  (r.ordinaryNoticeMailedByLimit = true ↔ timely) ∧
  (r.absentSuchMailingAnotherExpressPeriodNeededToAssessOrCollect = true ↔ ¬timely) ∧
  r.excessAssessmentPeriodCannotExpireBefore = extra

theorem noticeDetails_agrees (x : IncomeCase) (base extra : Date) (r : IncomeLimit) :
    noticeDetails x base extra = r ↔ noticeObligations x base extra r := by
  rcases r with ⟨a,b,c,d⟩
  unfold noticeDetails noticeObligations
  rw [IncomeLimit.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
  cases h : x.noticeMailed <;> simp [ordinaryNotice,h] <;> grind

def limitEvidence (x : IncomeCase) :=
  validPeriod x.record && x.holidays.all Date.valid && x.title11Prohibitions.all finished &&
    x.papers.all (fun s => s.receivedByFtb.valid) &&
    x.noticeMailed.all (fun m => m.valid && x.record.actualDay.stamp ≤ m.stamp)

def limitMissing := "Check filing, notice, holiday and admission dates, and the last prohibited day of each Title 11 stay."

def incomeRun (x : IncomeCase) : Outcome IncomeLimit :=
  if !returnForLimit x then .outside
  else if !limitEvidence x then .needs limitMissing
  else match lastServiceDay x, excessFloor x with
    | some b, some d => .ordinary (noticeDetails x b d)
    | _, _ => .needs limitMissing

def endpointLaw (x : IncomeCase) (b d : Date) : Prop :=
  anniversaryLaw x.record x.title11Prohibitions x.holidays b ∧
    ∃ extra, extraFloor b x.papers extra ∧ Returns.following extra x.holidays = some d

theorem endpoint_agrees (x : IncomeCase) (b d : Date) :
    lastServiceDay x = some b ∧ excessFloor x = some d ↔ endpointLaw x b d := by
  simp only [endpointLaw,←suspendedAnniversary_agrees,←extraExpiry_agrees,excessFloor]
  by_cases h : lastServiceDay x = some b <;> simp_all [lastServiceDay]

def incomeLaw (x : IncomeCase) : Outcome IncomeLimit → Prop
  | .outside => ¬ ordinaryTaxpayerLimit x
  | .needs s => ordinaryTaxpayerLimit x ∧ s = limitMissing ∧
      (limitEvidence x = false ∨ ¬∃ b d, endpointLaw x b d)
  | .ordinary r => ordinaryTaxpayerLimit x ∧ limitEvidence x ∧
      ∃ b d, endpointLaw x b d ∧ noticeObligations x b d r
  | .special _ => False

theorem incomeNotice_agrees (x : IncomeCase) (y : Outcome IncomeLimit) :
    incomeRun x = y ↔ incomeLaw x y := by
  cases y <;> simp only [incomeLaw,incomeRun,←taxpayerLimit_agrees,←endpoint_agrees,←noticeDetails_agrees]
  all_goals cases returnForLimit x <;> cases limitEvidence x <;>
    cases lastServiceDay x <;> cases excessFloor x <;> simp [and_assoc,eq_comm]

def lastDayAdmission : TaxAdmission := ⟨.otherWriting,true,true,12000,⟨2030,4,15⟩⟩

def taxNotice : IncomeCase :=
  ⟨earlyFiled,.ownRequiredReturn,false,false,false,[],[lastDayAdmission],some ⟨2030,4,15⟩,[]⟩

def incomeDeficiencyWindow : Rule := rule incomeLaw incomeRun incomeNotice_agrees taxNotice

theorem signed_admission_only_moves_floor_for_excess :
    incomeRun taxNotice = .ordinary ⟨⟨2030,4,15⟩,true,false,⟨2030,6,14⟩⟩ ∧
    incomeRun {taxNotice with filer := .incomeItemSource} = .outside ∧
    incomeRun {taxNotice with papers := [{lastDayAdmission with document := .amendedReturn}]} =
      .ordinary ⟨⟨2030,4,15⟩,true,false,⟨2030,4,15⟩⟩ := by decide +kernel

def sameStay : Prohibition := ⟨⟨2029,3,1⟩,some ⟨2029,3,1⟩⟩

theorem concurrent_prohibitions_count_once :
    suspendedAnniversary earlyFiled [sameStay,sameStay] [] = some ⟨2030,6,17⟩ ∧
    incomeRun {taxNotice with title11Prohibitions := [{sameStay with lastProhibitedDay := none}]} =
      .needs limitMissing := by decide +kernel

def saturdayExpiry (stayDay : Nat) : IncomeCase :=
  let blocked := Date.mk 2030 4 stayDay
  {taxNotice with
    record := {earlyFiled with actualDay := ⟨2026,4,20⟩}
    papers := []
    noticeMailed := some ⟨2030,6,24⟩
    title11Prohibitions := [⟨blocked,some blocked⟩]}

theorem title11_during_weekend_extension :
    incomeRun (saturdayExpiry 21) = .ordinary ⟨⟨2030,6,24⟩,true,false,⟨2030,6,24⟩⟩ ∧
    lastServiceDay (saturdayExpiry 22) = some ⟨2030,6,24⟩ ∧
    incomeRun (saturdayExpiry 23) = .ordinary ⟨⟨2030,4,22⟩,false,true,⟨2030,4,22⟩⟩ ∧
    lastServiceDay {saturdayExpiry 23 with holidays := [⟨2030,4,22⟩]} = some ⟨2030,6,24⟩ := by
  decide +kernel

theorem later_prohibition_during_shifted_weekend :
    let later : Prohibition := ⟨⟨2030,6,16⟩,some ⟨2030,6,16⟩⟩
    suspendedAnniversary earlyFiled [later,sameStay] [] = some ⟨2030,8,19⟩ ∧
    suspendedAnniversary earlyFiled [sameStay,later,later] [] = some ⟨2030,8,19⟩ := by
  decide +kernel

end TaxLaw.CheckCalifornia
