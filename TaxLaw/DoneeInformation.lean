import TaxLaw.FarmDonation
namespace TaxLaw.Sections
open Lean
open California Charity
inductive ListedField where
  | donorNameAddressTIN | propertyDescription | contributionDate
  | proceeds | disposalDate | useDescription | relationStatement
  | certificationUnder170e7 | properlyAllocableNetIncome
  | doneeNameAddressYearEIN | additionalFormDetails
  deriving Repr,DecidableEq,ToJson
def baseFields := [ListedField.donorNameAddressTIN,.propertyDescription,.contributionDate]
def disclosure (ip certificationMade : Bool) : List ListedField :=
  baseFields ++ (if ip then [.properlyAllocableNetIncome,.doneeNameAddressYearEIN,.additionalFormDetails] else
    [.proceeds,.disposalDate,.useDescription,.relationStatement] ++
       if certificationMade then [.certificationUnder170e7] else [])

theorem two_returns (ip attach : Bool) :
    (ListedField.properlyAllocableNetIncome ∈ disclosure ip attach ↔ ip) ∧
    (ListedField.certificationUnder170e7 ∈ disclosure ip attach ↔ ¬ip ∧ attach) ∧
    (∀ f ∈ baseFields, f ∈ disclosure ip attach) := by
  cases ip <;> cases attach <;> simp [disclosure,baseFields]

structure Items where
  monetary : Bool
  signedSpecificAppraisalOn8283AtOriginalAcceptance : Bool
  -- A set or all non-public shares are treated together.
  entireItem : Nat
  consumedOrDistributedFreeForExemptPurpose : Bool
  deriving Repr,ToJson,FromJson
def exceptions8282 (p : Items) :=
  p.monetary || (p.signedSpecificAppraisalOn8283AtOriginalAcceptance && p.entireItem ≤ 500) ||
    p.consumedOrDistributedFreeForExemptPurpose
def return8282 (p : Items) (r : DoneeRecords) := (report6050L r).1 && !exceptions8282 p
def send8282 (p : Items) (r : DoneeRecords) (disposed : Date)
    (firstLearnedAfterNotFilingWithNoReasonToKnow : Option Date) :=
  if return8282 p r then
    some (match firstLearnedAfterNotFilingWithNoReasonToKnow with
      | none => Statute.plusDays 125 disposed
      | some learned => Statute.plusDays 60 learned)
  else none
theorem item_and_group (p : Items) (r : DoneeRecords) :
    return8282 p r ↔ r.deductionClaimed ∧ ¬r.publiclyTraded ∧ ¬p.monetary ∧
       5000 < r.totalSimilarItems ∧ r.disposedWithinThreeYears ∧
       (p.signedSpecificAppraisalOn8283AtOriginalAcceptance → 500 < p.entireItem) ∧
       ¬p.consumedOrDistributedFreeForExemptPurpose := by
  simp [return8282,report6050L,exceptions8282]; grind
theorem report_when_known (p : Items) (r : DoneeRecords) (d l : Date) (yes : return8282 p r) :
    send8282 p r d none = some (Statute.plusDays 125 d) ∧
    send8282 p r d (some l) = some (Statute.plusDays 60 l) := by simp [send8282,yes]

def ipYear (start finish received firstOut : Nat) :=
  start ≤ finish && received < firstOut && start < firstOut && received ≤ finish
theorem is_specified (u v a b : Nat) :
    ipYear u v a b ↔ ∃ day, u ≤ day ∧ day ≤ v ∧ a ≤ day ∧ day < b := by
  simp [ipYear];constructor
  · intro h; exact ⟨max u a,by omega⟩
  · rintro ⟨day,h⟩; omega

def return8899 (eligibleAndNotified eligiblePeriod : Bool) (netIncome : Nat) :=
  eligibleAndNotified && eligiblePeriod && netIncome > 0
theorem ip_information (a p : Bool) (income reported index : Nat) :
    (¬return8899 a p income → creditIP a p index income reported = 0) ∧
    creditIP a p index income 0 = 0 := by
  simp [return8899,creditIP,pct]; grind
end TaxLaw.Sections
