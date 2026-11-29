import TaxLaw.FinancialCompany
import TaxLaw.Procedure

namespace TaxLaw.CompanyLife
open California SourceReading

-- Article 4. Tax on the first full year that has also measured
-- a subsequent year's tax. Separate excess for each transferor.
structure FirstYear where
  commencing23222through24 : Bool
  firstFullBusinessYearMeasuredAgain : Bool
  taxPaid : Nat
  minimum : Nat
  allowedBefore : Nat
  ftbSatisfiedWithEvidence : Bool

def excess (x : FirstYear) :=
  if x.commencing23222through24 && x.firstFullBusinessYearMeasuredAgain &&
    x.ftbSatisfiedWithEvidence then x.taxPaid - x.minimum - x.allowedBefore else 0

structure Claim where
  dissolvedOrWithdrew : Bool
  lastReturnDay : Date
  chapter22LastDay : Date
  claim : Option Date
  grant : Date
  continuousFourYearSuspensionSince1975 : Bool
  self : FirstYear
  qualifyingReorganization : Bool
  distinctPriorTransferors : List FirstYear

def lastDay (x : Claim) :=
  max (Procedure.months x.lastReturnDay 48).stamp x.chapter22LastDay.stamp
def inTime (x : Claim) :=
  !x.continuousFourYearSuspensionSince1975 &&
    (x.grant.stamp ≤ lastDay x || x.claim.any (fun d => d.stamp ≤ lastDay x))
def openClaim (x : Claim) := x.dissolvedOrWithdrew && inTime x
def transferCredits (x : Claim) := (x.distinctPriorTransferors.map excess).sum

def own : Article "CA:23201" := ⟨direct openClaim (fun x => excess x.self)⟩
def additional : Article "CA:23202" := ⟨direct (fun x => openClaim x && x.qualifyingReorganization)
  (fun x => (transferCredits x,excess x.self+transferCredits x))⟩
def proofRequired : Article "CA:23203" := ⟨direct (fun x : FirstYear => !x.ftbSatisfiedWithEvidence) (fun _ => 0)⟩
def limitation : Article "CA:23204" := ⟨direct (fun _ => true) inTime⟩

theorem paid_once (x : FirstYear) (used : x.taxPaid ≤ x.minimum+x.allowedBefore) :
    excess x = 0 := by unfold excess; split <;> omega

theorem suspension_bar (x : Claim) (bar : x.continuousFourYearSuspensionSince1975 = true) :
    openClaim x = false := by simp [openClaim,inTime,bar]

-- Article 5. These commencing-taxpayer formulae are historical.
-- Do not apply solely because a new taxpayer begins in 2025.
structure Commences where
  year : Nat
  inFormationYear : Bool
  chapter3Before : Bool
  yearOneFull : Bool
  yearTwoFull : Bool
  terminal23332 : Bool
  firstYearMeasured : Nat
  firstCredit : Nat
  firstMeasuredAtSecondRate : Nat
  secondMeasured : Nat
  secondMeasuredAtThirdRate : Nat
  secondMinimum : Nat

def transitionThen (x : Commences) :=
  let pre := x.firstMeasuredAtSecondRate
  let first := x.firstYearMeasured-x.firstCredit
  let second := if x.yearOneFull then pre else if x.terminal23332 then x.secondMeasured
                else max x.secondMeasured pre
  (first, pre, second, second-pre, if x.yearTwoFull then some x.secondMeasuredAtThirdRate else none,
   "File within two months plus fifteen days. Use statutory full-length business years.")

def startedThen (x : Commences) := x.year < 1972 && !x.chapter3Before

def creditUnion : Article "CA:23221" := ⟨direct (fun x : Bool × Bool => x.1)
   (fun x => (if x.2 then 0 else 25,"On formation/qualification remit via SOS. FTB certifies exemptions and waivers."))⟩
def firstDuringFormation : Article "CA:23222" := ⟨direct
  (fun x => startedThen x && x.inFormationYear) transitionThen⟩
def nextShort (x : Commences) :=
  let due := if x.yearTwoFull && !x.terminal23332 then max x.firstMeasuredAtSecondRate x.secondMeasured
             else x.secondMeasured
  (x.firstMeasuredAtSecondRate,max x.secondMinimum due,x.yearTwoFull,"Full period exits short-period sequence.")
def repeatedShort : Article "CA:23222a" := ⟨direct (fun x => startedThen x && !x.yearOneFull) nextShort⟩
def firstAfterFormation : Article "CA:23223" := ⟨direct
  (fun x => startedThen x && !x.inFormationYear) transitionThen⟩
def formerlyIncome : Article "CA:23224" := ⟨direct (fun x : Commences => x.year < 1972 && x.chapter3Before)
  (fun x => (3,x.secondMeasured,x.secondMeasuredAtThirdRate,"Both returns due month 3 day 15 after year 2."))⟩
def nowIncome : Article "CA:23224.5" := ⟨direct (fun x : Commences => x.year ≥ 1972 && x.chapter3Before)
  (fun x => (3,x.year+1,"Full starting year in Chapter 3. Following year is commencement for §§23151.1 and 23183.1."))⟩
def adjustedBalance : Article "CA:23225" := ⟨direct (fun x : Nat × Nat => x.2 < x.1)
  (fun x => (x.1-x.2,18601))⟩
def deferredAllocation : Article "CA:23226" := ⟨direct
  (fun p : Bool × Bool × Bool => p.1 && (p.2.1 || p.2.2))
  (fun _ => "Deferred return. FTB may apportion income and attached deductions for avoidance prevention or clear reflection.")⟩

theorem not_new_in_2025 (x : Commences) (year : x.year = 2025) : startedThen x = false := by simp [startedThen,year]

-- Article 6. Federal findings refer to the applicable *adopted*
-- version. The referral to §23181 includes financial companies.
def reorganization : Article "CA:23251" := ⟨direct (fun _ : Option Bool => true)
  (fun federal368 => (368,federal368))⟩
def closeYear : Article "CA:23253" := ⟨direct (fun _ : Option Date × Franchise.Industry => true)
  (fun p => (p.1,p.1.map (fun _ => if p.2 == .operating then "23151.1" else "23181")))⟩

end TaxLaw.CompanyLife
