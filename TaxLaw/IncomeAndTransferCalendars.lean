import TaxLaw.ParagraphJudgments
import TaxLaw.ReturnDates
import TaxLaw.SignsAndPlace
import TaxLaw.DeathReporting
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure OfficeCalendar where
  dcHolidays : List Date
  officeInDistrictOutsideDC : Bool
  statewideHolidaysThere : List Date
  deriving Repr, ToJson, FromJson

def federalClosed (c : OfficeCalendar) :=
   c.dcHolidays ++ (if c.officeInDistrictOutsideDC then c.statewideHolidaysThere else [])

def realLastDay (c : OfficeCalendar) (last : Date) (authorizedInstead : Option Date) :=
   Returns.following (authorizedInstead.getD last) (federalClosed c)

theorem extended_day_first (c : OfficeCalendar) (old auth day : Date)
    (found : realLastDay c old (some auth) = some day) :
    Secured.openDay (federalClosed c) day ∧ ∃ before after,
       (List.range 32).map (fun n => California.Statute.plusDays n auth) = before ++ day :: after ∧
       ∀ prior ∈ before, !(Secured.openDay (federalClosed c) prior) :=
   Returns.first_open auth day (federalClosed c) found

inductive ReturnKind where
 | income6012or6013or6017
 | partnership6031 | sCorp6037 | cCorporation | disc6011c
 | personNRA (wagesSubjectToChapter24 : Bool)
 | foreignCorporation (usOfficeOrBusiness formerFSC : Bool)
 | exemptCooperative
 | cooperative1381a2 (requiredToPayHalfInPatronage paidHalfInMostRecentNetYear : Bool)
 | exempt501a (employeeTrust401a : Bool)
 deriving Repr, DecidableEq, ToJson, FromJson

def filingKind (start endYear : Date) : ReturnKind → Returns.TaxForm
 | .income6012or6013or6017 => .ordinary
 | .partnership6031 | .sCorp6037 => .partnershipOrS
 | .cCorporation => .cCorp (endYear.month==6 && start.year<2026)
 | .disc6011c => .disc
 | .personNRA subject => .nra subject
 | .foreignCorporation office fsc => .foreignCorp (office || fsc)
 | .exemptCooperative => .coop true
 | .cooperative1381a2 obliged paid => .coop (obliged || paid)
 | .exempt501a employee => .exempt501 employee

structure IncomeYear where
  kind : ReturnKind
  first : Date
  last : Date
  office : OfficeCalendar
  deriving Repr, ToJson, FromJson

def validIncomeYear (q : IncomeYear) :=
  q.first.valid && q.last.valid && q.first.stamp≤q.last.stamp
def monthsToReturn (q : IncomeYear) := Returns.dueMonth (filingKind q.first q.last q.kind)
def nominalIncomeDay (q : IncomeYear) := Returns.fifteenth q.last (monthsToReturn q)

inductive DeadlineEffect where
 | guidance (effect : String)
 | finalDay (act : String) (result : Option Date)
 | consideredTimely
 | monthsAllowed (act : String) (count : Option Nat)
 | range (rule : String) (first last : Date)
 | extraDays (number : Nat)
 deriving DecidableEq, Repr, ToJson

def deadlineRule (subject except : Bool) (s : String) : Norm DeadlineEffect :=
    clause subject except (.guidance s)
abbrev DeadlineRows := List (List (Norm DeadlineEffect))
def issueDate (test : Bool) (purpose : String) (d : Option Date) : Norm DeadlineEffect :=
    clause test False (.finalDay purpose d)

def incomeCalendar (q : IncomeYear) : DeadlineRows :=
  let n := monthsToReturn q
  let k := q.kind
  let deadline := realLastDay q.office (nominalIncomeDay q) none
  let day := fun test => issueDate (validIncomeYear q && test) "Return under §6072" deadline
  let dividend := n==9 && k != .disc6011c
  [[day (n==4),day (n==3 && k == .cCorporation),
    deadlineRule (n==3 && k == .cCorporation) false "Use transitional third month for June close with pre-2026 start."],
   [day (k == .partnership6031 || k == .sCorp6037 || k == .disc6011c)],
   [day (n==6)],
   [deadlineRule dividend false "Qualifying cooperative."],
   [deadlineRule (k == .exemptCooperative) false "Exempt association under §1381(a)(1)."],
   [deadlineRule (dividend && k != .exemptCooperative) false
      "Obligation or prior payment of patronage dividends ≥50% of applicable net earnings."],
   [day dividend],[day (n==5)]]

structure TransferDates where
  death : Option Date
  filingRequired6018 : Bool
  giftYear : Nat
  filingRequired6019 : Bool
  extendedEstateDue : Option Date
  calendarIncomeExtensionForGiftYear : Option Date
  office : OfficeCalendar
  deriving Repr, ToJson, FromJson

def estateLast (q : TransferDates) :=
  (q.death.filter Date.valid).map (fun d => q.extendedEstateDue.getD (Succession.dueEstate d))

def anyDonorDeath (q : TransferDates) := q.death.any (fun d => d.valid && d.year==q.giftYear)
def rawGiftLast (q : TransferDates) :=
  let limit := if anyDonorDeath q then estateLast q else none
  Succession.dueGift (q.calendarIncomeExtensionForGiftYear.getD ⟨q.giftYear+1,4,15⟩) limit

theorem gift_not_later (q : TransferDates) (h : anyDonorDeath q) (d : Date)
    (dead : estateLast q=some d) : (rawGiftLast q).stamp ≤ d.stamp := by
  simp only [rawGiftLast,h,↓reduceIte,dead,Succession.dueGift,Option.getD_some,Succession.firstDate]
  split <;> omega

def transferCalendar (q : TransferDates) : DeadlineRows :=
  let actual := fun d => realLastDay q.office d none
  [[issueDate q.filingRequired6018 "Estate, nine months or extended" ((estateLast q).bind actual)],
   [issueDate q.filingRequired6019 "Gift return after extensions and death cap" (actual (rawGiftLast q))],
   [deadlineRule (q.filingRequired6019 && q.calendarIncomeExtensionForGiftYear.isSome) false
       "Calendar-year subtitle A extension also extends the corresponding annual gift return."],
   [deadlineRule (q.filingRequired6019 && anyDonorDeath q) false "Gift return cannot be later than extended estate deadline."]]

def emptyCalendar : OfficeCalendar := ⟨[],false,[]⟩
def juneCorporation : IncomeYear := ⟨.cCorporation,⟨2025,7,1⟩,⟨2026,6,30⟩,emptyCalendar⟩
def donorDates : TransferDates :=
  ⟨some ⟨2025,7,20⟩,true,2025,true,none,some ⟨2026,10,15⟩,emptyCalendar⟩

theorem two_caps :
    nominalIncomeDay juneCorporation=⟨2026,9,15⟩ ∧ rawGiftLast donorDates=⟨2026,4,20⟩ ∧
    realLastDay ⟨[],true,[⟨2026,2,2⟩]⟩ ⟨2026,1,31⟩ none=some ⟨2026,2,3⟩ ∧
    realLastDay ⟨[],false,[⟨2026,2,2⟩]⟩ ⟨2026,1,31⟩ none=some ⟨2026,2,2⟩ := by decide +kernel
end TaxLaw.CodeConstructionLaw
