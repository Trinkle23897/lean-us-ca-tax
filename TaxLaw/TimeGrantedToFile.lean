import TaxLaw.IncomeAndTransferCalendars
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (FederalExtension TimeCA)
deriving instance Repr, ToJson, FromJson for TimeCA

structure ExtendedFiling where
  taxYear : IncomeYear
  abroad : Bool
  corporationTimelyFiledFormAndEstimatedPayment : Bool
  applicable7004InstructionConfirmed : Bool
  return1120POL : Bool
  noticeTerminatingMailed : Option Date
  terminationDateInNotice : Option Date
  deriving Repr, ToJson, FromJson

def permitsCorporateExtension : ReturnKind → Bool
  | .income6012or6013or6017 | .personNRA _ | .partnership6031 | .exempt501a true => false
  | _ => true

def automaticFacts (q : ExtendedFiling) : FederalExtension :=
   let y := q.taxYear
   let first := q.noticeTerminatingMailed
   let last := q.terminationDateInNotice
   let md := if y.last.month == 6 then 630 else 100*y.last.month+y.last.day
   ⟨q.abroad,validIncomeYear y && permitsCorporateExtension y.kind && q.corporationTimelyFiledFormAndEstimatedPayment,
     y.kind == .cCorporation,y.first.year,md,first.any Date.valid && last.any Date.valid,
     civilDay (last.getD y.last) - civilDay (first.getD y.last)⟩

def noticeShortens (q : ExtendedFiling) (d : Date) :=
  let authorized := (Returns.extensionUS (automaticFacts q)).mayTerminateByNotice
  if authorized then Succession.firstDate d (q.terminationDateInNotice.getD d) else d

def extendedByMonths (x : ExtendedFiling) (n : Nat) :=
  let original := nominalIncomeDay x.taxYear
  realLastDay x.taxYear.office original (some (noticeShortens x (Procedure.months original n)))

def automaticText (q : ExtendedFiling) :=
  (Returns.extensionUS (automaticFacts q)).statutoryCorporateAutomaticMonths

-- Form 7004, 2025 instructions. Keep the agency treatment under
-- §6081(a) alongside the literal December transition in §6081(b).
def corporation7004 (q : ExtendedFiling) :=
  if q.applicable7004InstructionConfirmed then
    (automaticText q).map (fun n => if n==7 && !q.return1120POL then 7 else 6)
  else none

def extensionCalendar (q : ExtendedFiling) : DeadlineRows :=
  let e := Returns.extensionUS (automaticFacts q)
  [[clause True False (.monthsAllowed "Maximum discretionary extension of required document, ordinary cap except abroad" e.generalMaxMonths)],
   [clause (automaticText q).isSome False (.monthsAllowed "Statutory corporate extension" (automaticText q)),
    issueDate (automaticText q).isSome "Corporate statutory date" ((automaticText q).bind (extendedByMonths q)),
    issueDate (corporation7004 q).isSome "Corporate Form 7004 instruction date" ((corporation7004 q).bind (extendedByMonths q)),
    deadlineRule e.mayTerminateByNotice false "Secretary may terminate by mailing at least ten days before the termination date."],
   [deadlineRule true false "Consult §§7508 and 7508A for exceptional postponement."]]

def corporateTiming (june : Bool) : ExtendedFiling :=
  let year := if june then juneCorporation else
     {juneCorporation with first:=⟨2025,1,1⟩,last:=⟨2025,12,31⟩}
  ⟨year,false,true,true,false,none,none⟩

theorem corporate_2025_end_dates :
  let a := corporateTiming true
  let b := corporateTiming false
  (automaticText a).bind (extendedByMonths a) = some ⟨2027,4,15⟩ ∧
  (automaticText b).bind (extendedByMonths b) = some ⟨2026,9,15⟩ ∧
  (corporation7004 b).bind (extendedByMonths b) = some ⟨2026,10,15⟩ := by decide +kernel

structure StateTime where
  yearBegan : Date
  standardTerms : TimeCA
  statedAbroadDeadline : Option Date
  stateHolidays : List Date
  deriving Repr, ToJson, FromJson

def stateExtended (u : StateTime) :=
  let x := u.standardTerms
  let last := if x.abroad && x.requirementsMetByAbroadDate then u.statedAbroadDeadline else Returns.extendedCA x
  last.bind (fun d => Returns.following d u.stateHolidays)

def statePayDay (u : StateTime) :=
  Returns.following (Returns.finalDates u.standardTerms).2 u.stateHolidays

theorem extension_only_affects_return (u : StateTime) (n : Nat) :
   statePayDay {u with standardTerms:={u.standardTerms with extensionMonthsGranted:=n}} =
     statePayDay u := rfl

def statePeriods (u : StateTime) : DeadlineRows :=
   let x := u.standardTerms
   let active := u.yearBegan.valid && x.yearEnd.valid && u.yearBegan.year≥2017 &&
     u.yearBegan.stamp≤x.yearEnd.stamp
   let extension := stateExtended u
   [[deadlineRule active false "FTB may grant reasonable filing extensions for required documents in its prescribed form.",
     clause active (x.partnership18633or18633_5 ∨ x.abroad) (.monthsAllowed "Ordinary maximum" (some 6)),
     issueDate active "Final filing day under stated orders" extension],
    [issueDate (active && x.abroad && !x.requirementsMetByAbroadDate)
         "Abroad, no later approved extension" extension],
    [clause (active ∧ x.partnership18633or18633_5) False (.monthsAllowed "Partnership maximum" (some 7))],
    [issueDate active "Payment due" (statePayDay u),
     deadlineRule active false "Apply underpayment penalties without regard to filing extension."],
    [deadlineRule active false "FTB may separately extend payment reasonably upon good cause."],
    [deadlineRule active false "Amended extension rules apply for years starting on or after January 1, 2017."]]

def automaticOctober : StateTime :=
  ⟨⟨2025,1,1⟩,⟨⟨2025,12,31⟩,⟨2026,4,15⟩,⟨2026,4,15⟩,false,false,6,false,none⟩,none,[]⟩

theorem october_and_april :
  stateExtended automaticOctober=some ⟨2026,10,15⟩ ∧ statePayDay automaticOctober=some ⟨2026,4,15⟩ :=
  by decide +kernel
end TaxLaw.CodeConstructionLaw
