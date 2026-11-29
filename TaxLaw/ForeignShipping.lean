import TaxLaw.DebtorEstate
namespace TaxLaw.Elections
open Lean SourceReading Markets
open California (Date)

structure Vessel where
  usDocumented : Bool
  selfOrCombinedPropulsion : Bool
  deadweight : Nat
  netTons : Nat
  operatingInterest : Fraction
  foreignTradeDays : Nat
  otherDomesticDays : Nat
  temporaryWithTimelyNoticeIntentionAndPriorUse : Bool
  bareboatOut : Bool
  surplusTermAtMostThreeOrReturnedToGroup : Bool
  includedShareAfter883 : Fraction
  deriving Repr, ToJson, FromJson
def qualifyingUse (q : Vessel) :=
  q.usDocumented && q.selfOrCombinedPropulsion && q.deadweight ≥ 6000 &&
  q.foreignTradeDays > 0 && q.foreignTradeDays+q.otherDomesticDays ≤ 365 &&
  (q.otherDomesticDays == 0 || (q.otherDomesticDays ≤ 30 && q.temporaryWithTimelyNoticeIntentionAndPriorUse)) &&
  q.operatingInterest.valid && q.operatingInterest.owned > 0 && q.includedShareAfter883.valid &&
  (!q.bareboatOut || q.surplusTermAtMostThreeOrReturnedToGroup)
def shippingActivity (first : Bool) (preceding beforeThat : Fraction) :=
  lookThrough25 preceding && (first || lookThrough25 beforeThat)
def qualifyingOperator : Article "US:1355" :=
  ⟨direct (fun x : Bool × List Vessel × Bool × Fraction × Fraction => x.1 && x.2.1.any qualifyingUse)
     (fun x => shippingActivity x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩
structure ElectionS where
  groupTimelyOrContinuing : Bool
  firstElectionYear : Bool
  taxYearNumberAfterTerminatedYear : Option Nat
  secretaryConsents : Bool
  priorOwnedOrBareboat : Fraction
  previousOwnedOrBareboat : Fraction
  revoked : Option Date
  prospectiveRevocation : Option Date
  deriving Repr, ToJson, FromJson
def revokedFrom (made : Date) (specified : Option Date) :=
  match specified with
  | none => made.year + if made.month*100+made.day ≤ 415 then 0 else 1
  | some d => d.year + if d.month == 1 && d.day == 1 then 0 else 1
def effectiveS (x : ElectionS) :=
  x.groupTimelyOrContinuing &&
  shippingActivity x.firstElectionYear x.priorOwnedOrBareboat x.previousOwnedOrBareboat &&
  (x.secretaryConsents || x.taxYearNumberAfterTerminatedYear.all (fun n => n ≥ 5)) &&
  x.revoked.all (fun d => 2025 < revokedFrom d x.prospectiveRevocation)
def chooseShipping : Article "US:1354" :=
  ⟨direct (fun x : Bool × ElectionS => x.1) (fun x => effectiveS x.2)⟩
theorem revocation_dates :
    revokedFrom ⟨2025,4,15⟩ none = 2025 ∧ revokedFrom ⟨2025,4,16⟩ none = 2026 :=
  by decide +kernel

-- Daily amount in thousandths of dollars (Form 8902 lines 14-18).
-- No Great Lakes election. Split co-operators and foreign exclusions.
def millsDaily (tons : Nat) := 4*(min tons 25000)+2*(tons-25000)
def deemedCents (q : Vessel) :=
  let p := q.includedShareAfter883
  let i := q.operatingInterest
  scaled ((q.foreignTradeDays+q.otherDomesticDays)*millsDaily q.netTons)
    (i.owned*p.owned) (10*i.total*p.total)
def deemedShipping : Article "US:1353" := ⟨direct qualifyingUse deemedCents⟩
theorem upper_band (n : Nat) : millsDaily (25000+n) = 100000+2*n := by unfold millsDaily; omega
def tonTax (notionalCents : Nat) := (21*notionalCents+5000)/10000
def bothCorporate : Article "US:1352" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1) (fun x => x.2.1+tonTax x.2.2)⟩
end TaxLaw.Elections
