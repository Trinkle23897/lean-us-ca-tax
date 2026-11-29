import TaxLaw.PremiumMonths

namespace TaxLaw.Marketplace
open Lean SourceReading
open California (Date)

structure ForeignClaim where
  electedCredit : Bool
  actuallyAllowed901After904 : Nat
  limitedTax : Nat

def foreignTax : Article "US:27" := ⟨direct ForeignClaim.electedCredit (fun q => min q.limitedTax q.actuallyAllowed901After904)⟩

inductive Withheld where
  | chapter24 (withheldYear : Nat)
  | payrollSpecialRefund (wageYear : Nat)
  | backup (yearStartContainingReceipt : Date)

def startDate (starts : List Date) : Withheld → Option Nat
  | .backup day => some day.stamp
  | .chapter24 year | .payrollSpecialRefund year =>
    ((starts.filter (fun d => d.year == year)).map Date.stamp).max?

def wageCredit : Article "US:31" :=
  ⟨direct (fun q : List Date × Withheld × Nat => q.1.all Date.valid)
    (fun q => (startDate q.1 q.2.1).map (fun period => (period,q.2.2)))⟩
def sourceWithholding : Article "US:33" :=
  ⟨direct (fun p : Bool × Nat => p.1) (fun q => q.2)⟩

structure FuelUse where
  farm6420 : Nat
  amount6421 : Nat
  amount6427 : Nat
  timelyClaimPayable6421 : Nat
  timelyClaimPayable6427 : Nat
def counted (s : FuelUse) :=
  s.farm6420 + (s.amount6421-s.timelyClaimPayable6421) + (s.amount6427-s.timelyClaimPayable6427)
def preventTwoClaims : Article "US:34" :=
  ⟨direct (fun s => s.timelyClaimPayable6421 ≤ s.amount6421 &&
    s.timelyClaimPayable6427 ≤ s.amount6427) counted⟩

theorem separate_fuel_claims (s : FuelUse) (a : s.timelyClaimPayable6421 ≤ s.amount6421)
    (b : s.timelyClaimPayable6427 ≤ s.amount6427) :
    counted s + s.timelyClaimPayable6421+s.timelyClaimPayable6427 =
      s.farm6420+s.amount6421+s.amount6427 := by unfold counted; omega

structure Rebate where
  taxA : Nat
  allowedABDG : Nat
  refundableCWithout33 : Nat
  under1446 : Nat
  otherChapter3A : Nat
  election6013gOrH : Bool
  collectedOrAssessedLate : Nat

def excess (q : Rebate) :=
  let credited := q.refundableCWithout33 + q.under1446 +
    (if q.election6013gOrH then q.otherChapter3A else 0)
  (credited - (q.taxA - q.allowedABDG),q.collectedOrAssessedLate)

def deemedExcess : Article "US:6401" := ⟨direct (fun _ => true) excess⟩
def overpaid : Article "US:37" := ⟨deemedExcess.rule⟩

theorem partnership_no_election (q : Rebate) (a : q.otherChapter3A = 0) :
    excess {q with election6013gOrH := true} = excess {q with election6013gOrH := false} := by
  simp [excess,a]

def hctc : Article "US:35" :=
  ⟨direct (fun s : Nat × Bool × Nat => 2018 ≤ s.1 && s.1 ≤ 2021 && s.2.1)
    (fun s => DRD.ratio 29 40 s.2.2)⟩

def purchased (ymd : Nat) (extendedDuty eligiblePreMayContract : Bool) :=
  let before := if extendedDuty then (if eligiblePreMayContract then 20110701 else 20110501)
                else if eligiblePreMayContract then 20101001 else 20100501
  20080409 ≤ ymd && ymd < before

def installmentYear (year : Nat) := 2010 ≤ year && year ≤ 2024
structure OriginalClaim where
  bought : Date
  matchingOfficialDuty : Bool
  timelyWrittenContract : Bool
  claimedYear : Nat
  original : Nat
  noCessationAccelerationOrOtherEvent : Bool
def home2008 : Article "US:36" :=
  ⟨direct (fun q : OriginalClaim => q.bought.valid &&
      purchased q.bought.stamp q.matchingOfficialDuty q.timelyWrittenContract &&
      q.noCessationAccelerationOrOtherEvent)
    (fun q => if q.bought.year == 2008 && installmentYear q.claimedYear
      then DRD.ratio 1 15 q.original else 0)⟩

theorem ended (contract duty : Bool) (date : Nat) (late : 20110701 ≤ date) :
    !purchased date duty contract ∧ !installmentYear 2025 := by
  cases contract <;> cases duty <;> simp [purchased,installmentYear] <;> omega

end TaxLaw.Marketplace
