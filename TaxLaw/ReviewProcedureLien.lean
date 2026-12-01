import TaxLaw.ReviewProcedureCommon
import TaxLaw.CreationOfStateLiens

namespace TaxLaw.ReviewProcedure
open Lean CodeConstructionLaw StateProcedureLaw
open California (Date)

structure LienEvidence where
  debt : LienDebt
  -- For the §50109 quarterly fee, any date in the quarter. For §50110
  -- alternative periods supply the assigned day in dueUnder50123.
  storageQuarter : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

def quarter25 (day : Date) := Procedure.months ⟨day.year,3*day.quarter,25⟩ 1

def lienDay (src : String) (refs : List String) (x : LienEvidence) : Option Date := do
  let q := x.debt
  if src == "50123" && x.storageQuarter.isSome then
    let day ← x.storageQuarter
    guard (day.valid && x.holidays.all Date.valid)
    let regular ← Returns.following (quarter25 day) x.holidays
    guard (q.dueUnder50123.all (· == regular))
    return regular
  let (_,day) ← eventForLien src refs q
  return day

def expectedCollector (src : String) : Agency := if src == "41124.1" then .department else .board

def lateWaste (src : String) (r : ReturnForLien) :=
  src == "45451" && r.receivingAgency == .board &&
  [r.delinquentOn,r.filed,r.received,r.paymentDueWithExtensions].all Date.valid &&
  r.delinquentOn.stamp ≤ r.filed.stamp && r.filed.stamp ≤ r.received.stamp &&
  r.received.year ≤ r.paymentDueWithExtensions.year+1

def lienCorrection (src : String) (q : LienDebt) : ReviewEvidence.Effect :=
  if src == "50123" then .missing "Quarter under §50109, alternative period under §50110 or date the determination became final."
  else match q.basis with
    | .disclosed r =>
      if r.receivingAgency != expectedCollector src then
        .missing ("Receipt by the " ++ agencyName (expectedCollector src) ++ ". An income-tax filing with FTB cannot establish this date.")
      else if lateWaste src r then
        .conflict "§45451(b)(2) refers to the year following the §45151 fee due date without specifying a day. Identify the controlling day and take the later of that day and receipt."
      else .missing "Valid filing and receipt records, delinquency date and due date. Check any deemed filing before delinquency."
    | .jeopardy .. => .missing "Applicable jeopardy section, date of mailing or issue and any required receipt. Otherwise supply assessment finality."
    | .other => .missing "Date the assessment became final."

def lienAmount (src : String) (refs : List String) (x : LienEvidence) : Option Nat := do
  let _ ← lienDay src refs x
  guard (!x.debt.stay362)
  return lienBalance src x.debt

def lienQuestions (src : String) (refs : List String) (x : LienEvidence) : Findings :=
  let q := x.debt
  let d := lienDay src refs x
  let owed := lienBalance src q > 0
  let attached := lienAmount src refs x
  [showIf (owed && d.isNone) (lienCorrection src q),
   showIf (owed && d.isSome) (.date (d.getD ⟨0,0,0⟩)),
   showIf (owed && stateLienStay src q) (.barred "Creation of a §6757 lien during the §362 stay"),
   showIf (owed && q.stay362 && !stateLienStay src q)
     (.reference "11 USC §362(a)(4)–(5), (b) and (d). Check affected property, exceptions and stay relief before creation, perfection or enforcement."),
   showIf (owed && attached.isSome) (.right "Perfected and enforceable state tax lien subject to Government Code §7150 et seq."),
   showIf (owed && attached.isSome) (.cents (attached.getD 0))]

def correctedLien (src : String) : LienEvidence :=
  let record := {ftbDueReturn with
    receivingAgency := expectedCollector src,
    paymentDueWithExtensions := ⟨2025,4,25⟩, delinquentOn := ⟨2025,4,26⟩, ftbEstablishedOnRecord := none}
  let debt := {stayedProperty with basis := .disclosed record, stay362 := false}
  ⟨debt,if src == "50123" then some ⟨2025,3,31⟩ else none,[]⟩

def lienRule (src : String) (refs : List String) :=
  ReviewEvidence.rule (lienQuestions src refs) (correctedLien src)

theorem stay_blocks_unconditional_lien (src : String) (refs : List String) (x : LienEvidence)
    (stayed : x.debt.stay362 = true) : lienAmount src refs x = none := by
  cases h : lienDay src refs x <;> simp [lienAmount,h,stayed,guard]

set_option maxRecDepth 15000 in
theorem lien_collector_and_fee_dates :
    lienDay "30322" ["30241"] ⟨stayedProperty,none,[]⟩ = none ∧
    lienDay "41124.1" [] (correctedLien "41124.1") = some ⟨2025,4,26⟩ ∧
    lienDay "46421" ["46301"] (correctedLien "46421") = some ⟨2025,4,25⟩ ∧
    lienDay "50123" [] (correctedLien "50123") = some ⟨2025,4,25⟩ ∧
    lienAmount "6757" ["6536"] (correctedLien "6757") = some 361 := by decide +kernel

def wasteReturn (y : Nat) : ReturnForLien :=
  ⟨⟨y,3,1⟩,⟨y,3,2⟩,.board,⟨2025,4,26⟩,⟨2025,4,25⟩,none⟩

theorem unresolved_year_and_later_receipt :
    lateWaste "45451" (wasteReturn 2026) = true ∧
    disclosedLien "45451" (wasteReturn 2026) = none ∧
    disclosedLien "45451" (wasteReturn 2027) = some (.delinquent,⟨2027,3,2⟩) :=
  by decide +kernel
end TaxLaw.ReviewProcedure
