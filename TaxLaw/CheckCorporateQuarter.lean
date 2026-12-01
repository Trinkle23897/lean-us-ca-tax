import TaxLaw.CheckCorporateSalesDates

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- §6051.4(b)(2) excludes the January-through-June quarter cent in
    forecasting the SFEU. §6051.45 excludes that rate from revenues. -/
structure Certification where
  novemberYear : Nat
  lastJuneBalance : Int
  lastGeneralFundRevenues : Nat
  forecastJuneBalanceWithoutNewYearQuarterCent : Int
  forecastGeneralFundRevenues : Nat
  generalFundReserve : Int
  revenuesExcludingQuarterCent : Nat
  mayThroughSeptemberActual : Int
  mayRevisionForecastOfSamePeriod : Int
  deriving Repr, ToJson, FromJson

def aboveFormer (c : Certification) := decide (25 * c.lastJuneBalance > c.lastGeneralFundRevenues)
def aboveCurrent (c : Certification) :=
  decide (25 * c.forecastJuneBalanceWithoutNewYearQuarterCent > c.forecastGeneralFundRevenues)
def additionalTrigger (c : Certification) :=
  100 * c.generalFundReserve ≥ 3 * (c.revenuesExcludingQuarterCent : Int) &&
    c.mayThroughSeptemberActual ≥ c.mayRevisionForecastOfSamePeriod

def continueLevy (wasOn : Bool) (c : Certification) :=
  !additionalTrigger c && (if wasOn then !(aboveFormer c && aboveCurrent c) else !aboveCurrent c)

def Former (c : Certification) :=
  100 * c.lastJuneBalance > 4 * (c.lastGeneralFundRevenues : Int)
def NextJune (c : Certification) :=
  100 * c.forecastJuneBalanceWithoutNewYearQuarterCent > 4 * (c.forecastGeneralFundRevenues : Int)
def Overriding (c : Certification) :=
  3 * (c.revenuesExcludingQuarterCent : Int) ≤ 100 * c.generalFundReserve ∧
    c.mayRevisionForecastOfSamePeriod ≤ c.mayThroughSeptemberActual

theorem four_and_three (c : Certification) :
    (aboveFormer c ↔ Former c) ∧ (aboveCurrent c ↔ NextJune c) ∧
    (additionalTrigger c ↔ Overriding c) := by
  simp [aboveFormer,aboveCurrent,additionalTrigger,Former,NextJune,Overriding]
  omega

def LeviedNext (on : Bool) (c : Certification) :=
  ¬Overriding c ∧ ((on ∧ ¬(Former c ∧ NextJune c)) ∨ (¬on ∧ ¬NextJune c))

theorem renewal_and_resumption (on : Bool) (c : Certification) :
    continueLevy on c ↔ LeviedNext on c := by
  have h := four_and_three c
  cases on <;> simp [continueLevy,LeviedNext,←h.1,←h.2.1,←h.2.2]
  grind

inductive Recipient where
  | governor | legislature | board
  deriving Repr, DecidableEq, ToJson

structure FinanceDuty where
  certifyBothFourPercentFindingsTo : List Recipient
  certifyAndDetermineOverrideBy : Date
  priorExceeded : Bool
  forecastExceeds : Bool
  overrideForNextCalendarYear : Bool
  januaryFirst : Date
  ppmUponDueCertificationAndDetermination : Nat
  deriving Repr, DecidableEq, ToJson

def quarterDuty (c : Certification) : FinanceDuty :=
  ⟨[.governor,.legislature,.board],⟨c.novemberYear,11,1⟩,aboveFormer c,aboveCurrent c,
    additionalTrigger c,⟨c.novemberYear+1,1,1⟩, if continueLevy true c then 2500 else 0⟩

def CertifiedSchedule (c : Certification) (o : FinanceDuty) :=
  o.certifyBothFourPercentFindingsTo = [.governor,.legislature,.board] ∧
  o.certifyAndDetermineOverrideBy = ⟨c.novemberYear,11,1⟩ ∧
  (o.priorExceeded ↔ Former c) ∧ (o.forecastExceeds ↔ NextJune c) ∧
  (o.overrideForNextCalendarYear ↔ Overriding c) ∧ o.januaryFirst = ⟨c.novemberYear+1,1,1⟩ ∧
  ((LeviedNext true c ∧ o.ppmUponDueCertificationAndDetermination = 2500) ∨
    (¬LeviedNext true c ∧ o.ppmUponDueCertificationAndDetermination = 0))

theorem recipients_and_effect (c : Certification) (o : FinanceDuty) :
    quarterDuty c = o ↔ CertifiedSchedule c o := by
  have h := four_and_three c
  cases o
  simp [quarterDuty,CertifiedSchedule,←h.1,←h.2.1,←h.2.2,←renewal_and_resumption]
  grind

def quarterlyGap := "Fiscal totals for the November 2024 or 2025 determination"
def relevantNovember (c : Certification) :=
  (c.novemberYear == 2024 || c.novemberYear == 2025) && c.lastGeneralFundRevenues > 0 &&
    c.forecastGeneralFundRevenues > 0 && c.revenuesExcludingQuarterCent > 0

def directorCertification (c : Certification) :=
  requireFacts (relevantNovember c) quarterlyGap (assess true (!continueLevy true c) (quarterDuty c))

def DutyToCertify (c : Certification) (y : Outcome FinanceDuty) :=
  Supported (relevantNovember c) quarterlyGap
    (Determination True (¬LeviedNext true c) (CertifiedSchedule c) y) y

theorem annual_finance_determination (c : Certification) (y : Outcome FinanceDuty) :
    directorCertification c = y ↔ DutyToCertify c y := by
  apply supported Iff.rfl
  apply determines (by simp) _ (recipients_and_effect c)
  simp [←renewal_and_resumption]

def closeReserve : Certification := ⟨2025,400,10000,401,10000,300,10000,900,901⟩
def quarterCertification := rule DutyToCertify directorCertification annual_finance_determination closeReserve

theorem four_strict_three_inclusive :
    continueLevy true closeReserve ∧ ¬continueLevy false closeReserve ∧
    ¬continueLevy true {closeReserve with mayThroughSeptemberActual := 901} ∧
    ¬continueLevy true {closeReserve with lastJuneBalance := 401} ∧
    continueLevy false {closeReserve with forecastJuneBalanceWithoutNewYearQuarterCent := 400} := by
  decide +kernel

end TaxLaw.CheckCorporate
