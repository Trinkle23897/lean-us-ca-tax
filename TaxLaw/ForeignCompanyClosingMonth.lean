import TaxLaw.CompanyBusinessTests
import TaxLaw.ControlledForeign
import TaxLaw.WeeklyYear

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure RequiredYearHolder where
  id : Nat
  usShareholder951bOrAuthorized953c : Bool
  closingMonth : Nat
  sharesOnTestingDays : List Overseas.Equity
  monthsOfAdditionalShareholdersAttributedToThisHolder : List Nat
  deriving Repr, ToJson, FromJson
structure ClosingMonths where
  first : Date
  foreignAndCFCForSomePurpose : Bool
  regulatoryTestingDays : Option (List Date)
  holders : List RequiredYearHolder
  prescribedMonthIfNoCommonYear : Option Nat
  oneMonthElection : Bool
  specifiedNovember30AndFirstYearThereafter : Bool
  completeShareholders958OwnershipAndCalendarMethodVerified : Bool
  deriving Repr, ToJson, FromJson
def testing898 (x : ClosingMonths) := x.regulatoryTestingDays.getD [x.first]
def majorityHolders (x : ClosingMonths) :=
  x.holders.filter (fun h => h.usShareholder951bOrAuthorized953c &&
    !h.sharesOnTestingDays.isEmpty && h.sharesOnTestingDays.all Overseas.controlled)
def holderMonths (x : ClosingMonths) :=
  ((majorityHolders x).flatMap (fun h => h.closingMonth :: h.monthsOfAdditionalShareholdersAttributedToThisHolder)).eraseDups
def validCloseMonth (m : Nat) := decide (1 ≤ m ∧ m ≤ 12)
def yearOwnershipOK (x : ClosingMonths) :=
  let days := testing898 x
  let owners := x.holders.map (·.id)
  x.first.valid && (x.first.year == 2024 || x.first.year == 2025) &&
    x.completeShareholders958OwnershipAndCalendarMethodVerified &&
    !days.isEmpty && days.all (·.valid) && owners.eraseDups.length == owners.length &&
    x.holders.all (fun h => h.sharesOnTestingDays.length == days.length &&
      h.sharesOnTestingDays.all Overseas.shareOK && validCloseMonth h.closingMonth &&
      h.monthsOfAdditionalShareholdersAttributedToThisHolder.all validCloseMonth) &&
    x.prescribedMonthIfNoCommonYear.all validCloseMonth
def nextClosingDate (first : Date) (month : Nat) :=
  AccountingYear.monthEnd (if month < first.month then first.year+1 else first.year) month
def requiredAnnualPeriod (x : ClosingMonths) : Option (Date × Bool) := do
  guard (yearOwnershipOK x && x.foreignAndCFCForSomePurpose && !(majorityHolders x).isEmpty)
  let months := holderMonths x
  let required ← if months.length == 1 then months.head? else x.prescribedMonthIfNoCommonYear
  -- The old deferral was measured against the majority U.S. shareholder year.
  guard (x.first.stamp > 20251130 || !x.oneMonthElection || months.length == 1)
  let earlier := if required == 1 then 12 else required-1
  let election := if x.oneMonthElection then some (nextClosingDate x.first earlier) else none
  let q : Overseas.CorporateYear := ⟨x.first,true,true,nextClosingDate x.first required,election,
                                      x.specifiedNovember30AndFirstYearThereafter⟩
  let result := Overseas.useYear q
  guard (result.1.valid)
  return result
def corporateCalendarRows (x : ClosingMonths) : List Finding :=
  let controlling := majorityHolders x
  let months := holderMonths x
  let r := requiredAnnualPeriod x
  let endDate := r.map Prod.fst
  let ok := yearOwnershipOK x
  let election := x.oneMonthElection && x.first.stamp ≤ 20251130
  let satisfies := x.foreignAndCFCForSomePurpose && !controlling.isEmpty
  [optionalDate endDate ++ reviewIf (!ok || (satisfies && r.isNone)) "Verify all testing days, attributed holders, and any prescribed year.",
   countIf ok x.holders.length,
   instructionIf (ok && satisfies) "Specified foreign corporation.",
   instructionIf x.foreignAndCFCForSomePurpose "Controlled for at least one subpart F purpose.",
   countIf ok controlling.length,
   instructionIf (ok && !controlling.isEmpty) "A qualifying holder controls on every testing day.",
   instructionIf (ok && controlling.any (fun h => h.sharesOnTestingDays.any (fun e => 2*e.vote.owned > e.vote.total))) "Strict voting majority.",
   instructionIf (ok && controlling.any (fun h => h.sharesOnTestingDays.any (fun e => 2*e.value.owned > e.value.total))) "Strict value majority.",
   instructionIf ok "Apply both forms of §958 ownership.",
   countIf ok (x.holders.filter (·.usShareholder951bOrAuthorized953c)).length,
   optionalDate endDate ++ instructionIf (r.isSome && election) "Prior one-month deferral election." ++
     instructionIf (r.any Prod.snd) "First required year under P.L. 119-21 §70352. Apply the foreign-tax transition rules.",
   dateIf (r.isSome && months.length == 1) (nextClosingDate x.first (months.headD 12)),
   dateIf (r.isSome && months.length > 1) (endDate.getD x.first),
   countIf ok months.length,
   countIf ok controlling.length,
   countIf ok ((controlling.map (fun h => h.monthsOfAdditionalShareholdersAttributedToThisHolder.length)).sum),
   countIf ok (testing898 x).length,
   dateIf (ok && x.regulatoryTestingDays.isNone) x.first,
   countIf (ok && x.regulatoryTestingDays.isSome) (testing898 x).length]

def christmasClosing (startYear vote : Nat) : ClosingMonths :=
  ⟨⟨startYear,12,1⟩,true,none,[⟨1,true,12,[⟨⟨vote,10000⟩,⟨1,2⟩⟩],[]⟩],
     none,true,startYear == 2025,true⟩
theorem deferred_then_short_december :
    requiredAnnualPeriod (christmasClosing 2024 5001) = some (⟨2025,11,30⟩,false) ∧
    requiredAnnualPeriod (christmasClosing 2025 5001) = some (⟨2025,12,31⟩,true) ∧
    requiredAnnualPeriod (christmasClosing 2025 5000) = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
