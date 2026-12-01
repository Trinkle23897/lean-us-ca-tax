import TaxLaw.CheckCaliforniaEffectiveFiled

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

structure TradeReceipts where
  requiredToBeShown : Bool
  saleOfGoodsOrServicesReportedBeforeCosts : Nat
  deriving Repr, ToJson, FromJson

inductive DisclosedWhere where
  | inReturn | attachedStatement | elsewhereOrAbsent
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Values are nonoverlapping gross-income shortfalls, including any
    part caused by overstated unrecovered cost or other basis. -/
structure IncomeGap where
  properGrossCents : Nat
  declaredGrossCents : Nat
  understatementCausedByExcessBasis : Nat
  disclosure : DisclosedWhere
  apprisesFTBOfNature : Bool
  apprisesFTBOfAmount : Bool
  deriving Repr, ToJson, FromJson

def reportedSales (s : List TradeReceipts) :=
  ((s.filter (·.requiredToBeShown)).map (·.saleOfGoodsOrServicesReportedBeforeCosts)).sum

def includedGross : List TradeReceipts → Nat → Prop
  | [], amount => amount = 0
  | x::xs, amount => ∃ n, includedGross xs n ∧
      ((x.requiredToBeShown ∧ amount = n + x.saleOfGoodsOrServicesReportedBeforeCosts) ∨
       (¬x.requiredToBeShown ∧ amount = n))

theorem reportedSales_agrees (s : List TradeReceipts) (n : Nat) :
    reportedSales s = n ↔ includedGross s n := by
  induction s generalizing n with
  | nil => simp [reportedSales,includedGross,eq_comm]
  | cons x xs ih =>
    simp only [includedGross,←ih]
    cases h : x.requiredToBeShown <;> simp [reportedSales,h] <;> grind

def disclosedGap (x : IncomeGap) :=
  x.disclosure != .elsewhereOrAbsent && x.apprisesFTBOfAmount && x.apprisesFTBOfNature

def countedGap (x : IncomeGap) :=
  if disclosedGap x then x.understatementCausedByExcessBasis
  else x.properGrossCents - x.declaredGrossCents

def omittedAmount (x : IncomeGap) (n : Nat) : Prop :=
  let adequate := (x.disclosure = .inReturn ∨ x.disclosure = .attachedStatement) ∧
    x.apprisesFTBOfNature ∧ x.apprisesFTBOfAmount
  (adequate → n = x.understatementCausedByExcessBasis) ∧
  (¬adequate → n + x.declaredGrossCents = max x.properGrossCents x.declaredGrossCents)

theorem countedGap_agrees (x : IncomeGap) (n : Nat) :
    countedGap x = n ↔ omittedAmount x n := by
  cases h : x.disclosure <;> simp [countedGap,disclosedGap,omittedAmount,h] <;> grind

def omissionTotal (xs : List IncomeGap) := (xs.map countedGap).sum

def omittedSum : List IncomeGap → Nat → Prop
  | [], n => n = 0
  | x::xs, n => ∃ a b, omittedAmount x a ∧ omittedSum xs b ∧ a+b = n

theorem omissionTotal_agrees (xs : List IncomeGap) (n : Nat) :
    omissionTotal xs = n ↔ omittedSum xs n := by
  induction xs generalizing n with
  | nil => simp [omittedSum,omissionTotal,eq_comm]
  | cons x xs ih => simp [omittedSum,←countedGap_agrees,←ih,omissionTotal]

structure GrossReturn where
  ownRecord : PeriodRecord
  decisionDay : Date
  corporation : Bool
  statedNontradeGrossCents : Nat
  statedTradeSales : List TradeReceipts
  understatementItems : List IncomeGap
  holidays : List Date
  deriving Repr, ToJson, FromJson

def grossStated (x : GrossReturn) := x.statedNontradeGrossCents + reportedSales x.statedTradeSales

def extendedToSix (x : GrossReturn) :=
  decide (4 * omissionTotal x.understatementItems > grossStated x)

def exceededQuarter (x : GrossReturn) : Prop :=
  ∃ t n, includedGross x.statedTradeSales t ∧ omittedSum x.understatementItems n ∧
    n * 100 > (t+x.statedNontradeGrossCents)*25

theorem extendedToSix_agrees (x : GrossReturn) :
    extendedToSix x = true ↔ exceededQuarter x := by
  simp [extendedToSix,exceededQuarter,grossStated,←omissionTotal_agrees,←reportedSales_agrees]
  omega

def omissionLast (x : GrossReturn) :=
  Returns.following (Procedure.months (effectiveFiled x.ownRecord) 72) x.holidays

structure ExtendedLimit where
  statedGrossCents : Nat
  countedOmissionsCents : Nat
  noticeMayBeMailedThrough : Option Date
  courtCollectionMayStartWithoutAssessmentThrough : Option Date
  deriving Repr, DecidableEq, ToJson

def extendedPeriod (x : GrossReturn) : ExtendedLimit :=
  let through := if extendedToSix x then omissionLast x else none
  ⟨grossStated x,omissionTotal x.understatementItems,through,if x.corporation then through else none⟩

def describesExtended (x : GrossReturn) (w : ExtendedLimit) : Prop :=
  (∃ t, includedGross x.statedTradeSales t ∧ w.statedGrossCents = x.statedNontradeGrossCents + t) ∧
  omittedSum x.understatementItems w.countedOmissionsCents ∧
  (∀ d, w.noticeMayBeMailedThrough = some d ↔ exceededQuarter x ∧ ∃ anchor,
      deemedDay x.ownRecord anchor ∧ Returns.following (Procedure.months anchor (6*12)) x.holidays = some d) ∧
  (∀ d, w.courtCollectionMayStartWithoutAssessmentThrough = some d ↔
    w.noticeMayBeMailedThrough = some d ∧ x.corporation)

theorem extendedPeriod_agrees (x : GrossReturn) (w : ExtendedLimit) :
    extendedPeriod x = w ↔ describesExtended x w := by
  rcases w with ⟨a,b,c,d⟩
  unfold extendedPeriod describesExtended
  rw [ExtendedLimit.mk.injEq,option_iff_some _ c,option_iff_some _ d]
  simp only [←reportedSales_agrees,←omissionTotal_agrees,←extendedToSix_agrees,←effectiveFiled_agrees]
  cases extendedToSix x <;> cases x.corporation <;> simp [grossStated,omissionLast] <;> grind

def omissionEvidence (x : GrossReturn) :=
  validPeriod x.ownRecord && x.decisionDay.valid && x.ownRecord.actualDay.stamp ≤ x.decisionDay.stamp &&
  x.understatementItems.all (fun i => i.understatementCausedByExcessBasis ≤ i.properGrossCents - i.declaredGrossCents) &&
  x.holidays.all Date.valid && (omissionLast x).isSome

def grossMissing :=
  "Check the return, decision and holiday dates. Basis understatement cannot exceed an item's gross shortfall."

def grossCaseRun (x : GrossReturn) : Outcome ExtendedLimit :=
  recordWhen (filingRecord x.ownRecord && x.decisionDay.stamp ≥ 20251001)
    (omissionEvidence x) grossMissing (extendedPeriod x)

def grossCaseLaw (x : GrossReturn) : Outcome ExtendedLimit → Prop :=
  recordLaw (x.decisionDay.stamp ≥ 20251001 ∧ x.ownRecord.kind ≠ .other ∧ x.ownRecord.kind ≠ .taxPaymentFor19306)
    (omissionEvidence x) grossMissing (describesExtended x)

theorem grossCase_agrees (x : GrossReturn) (y : Outcome ExtendedLimit) :
    grossCaseRun x = y ↔ grossCaseLaw x y := by
  apply record_agrees
  · simp [filingRecord]; grind
  · rfl
  · exact extendedPeriod_agrees x

def basisExample (basis : Nat) : GrossReturn :=
  ⟨{earlyFiled with kind := .part11Return},⟨2026,12,1⟩,true,25000,[⟨true,75000⟩],
   [⟨26000,0,basis,.attachedStatement,true,true⟩],[]⟩

def substantialOmission : Rule := rule grossCaseLaw grossCaseRun grossCase_agrees (basisExample 25001)

theorem disclosed_basis_still_counts_above_one_quarter :
    grossCaseRun (basisExample 25000) = .ordinary ⟨100000,25000,none,none⟩ ∧
    grossCaseRun (basisExample 25001) = .ordinary ⟨100000,25001,some ⟨2032,4,15⟩,some ⟨2032,4,15⟩⟩ ∧
    grossCaseRun (basisExample 0) = .ordinary ⟨100000,0,none,none⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
