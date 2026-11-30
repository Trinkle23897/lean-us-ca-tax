import TaxLaw.DealerAndSupplierPrepayments
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def concurrentAdvancePenalty (q : PrepaymentAccount) :=
  let refs := if q.activity.motor then ["7655","7660","7662","7672","7673","7726"]
              else ["6484","6485","6511","6514","6591"]
  q.alsoSubjectTo.any refs.contains
def prepaymentStatus (q : PrepaymentAccount) : Option Merchants.Status := do
  guard (prepaymentRequired q && q.asOf.valid && q.holidays.all Date.valid && q.returnDate.all Date.valid &&
     q.fullyPaidBy.all Date.valid && q.amounts.all (fun p => p.paid.all Date.valid))
  let timelyEnd ← Returns.following q.activity.due q.holidays
  let due := q.activity.minimum
  let timely := totalPrepaidThrough q false timelyEnd
  if timely ≥ due then return .satisfied
  let beforeEnd := totalPrepaidThrough q true q.activity.last
  if beforeEnd ≥ due then return .lateBeforeLastDay (beforeEnd - timely)
  let regularEnd ← Returns.following q.activity.last q.holidays
  guard (regularEnd.stamp < q.asOf.stamp)
  if beforeEnd > 0 then return .deficiency (due - beforeEnd)
  if q.returnDate.any (·.stamp ≤ regularEnd.stamp) && q.fullyPaidBy.any (·.stamp ≤ regularEnd.stamp) then
    return .missedTimelyQuarter q.activity.normalAmount
  return .quarterAlsoLate
structure PrepaymentCharge where
  earlyLate : Nat
  missed : Nat
  negligentMissing : Nat
  negligentShort : Nat
  capBase : Nat
  splitOrPartial : Bool
  deriving Repr, DecidableEq
def computeAdvanceCharge (q : PrepaymentAccount) (stage : Merchants.Status) : PrepaymentCharge :=
  let facts : Merchants.ErrorFacts := ⟨true,false,stage,q.negligentOrIntentionalDisregard,concurrentAdvancePenalty q⟩
  let paid := totalPrepaidThrough q true q.activity.last
  match stage with
  | .lateBeforeLastDay part => ⟨Merchants.smallFine facts,0,0,0,paid,part != paid⟩
  | .missedTimelyQuarter base =>
      let high := Merchants.aggravated facts
      let fine := match q.activity with
         | .supplier m => ElectronicExcise.missed95 m.currentTaxCents high
         | .sales _ => if high then Merchants.bigFine facts else Merchants.smallFine facts
      ⟨0,if high then 0 else fine,if high then fine else 0,0,base,false⟩
  | .deficiency _ => ⟨0,0,0,Merchants.bigFine facts,paid,true⟩
  | _ => ⟨0,0,0,0,paid,false⟩
def advanceCharges (q : PrepaymentAccount) :=
  (prepaymentStatus q).map (computeAdvanceCharge q)
def prepaymentFaultRows (src : String) (q : PrepaymentAccount) : Plan Effect :=
  let fuel := ["7659.5","7659.6","7659.7"].contains src
  let active := q.activity.motor == fuel && prepaymentRequired q
  let all := advanceCharges q
  let assessment := all.getD ⟨0,0,0,0,0,false⟩
  let check := clause (active && (all.isNone || assessment.splitOrPartial || prepaymentStatus q == some .quarterAlsoLate)) False
      (Effect.review "Verify partial payments, applicable method and the final return/payment. Period may still be open.")
  let amount (x : Nat) := [clause (active && x > 0) False (Effect.cents x)]
  let high := assessment.negligentMissing + assessment.negligentShort
  let special := concurrentAdvancePenalty q
  ⟨src,if src == "6476" || src == "7659.5" then [amount assessment.earlyLate ++
        [clause (active && assessment.earlyLate > 0) False (.rate 600 1),check]]
   else if src == "6477" || src == "7659.6" then [amount assessment.missed ++
        [clause (active && assessment.missed > 0) False (.rate 600 1),
         clause (active && assessment.negligentMissing > 0) False (.instruction "Apply 10% for negligence in place of 6%."),check]]
   else [amount assessment.negligentMissing ++
           [clause (active && assessment.negligentMissing > 0) False (.instruction "Use 10% instead of 6% for the missed payment."),check],
         amount assessment.negligentShort ++
           [clause (active && assessment.negligentShort > 0) False (.instruction "Use 10% of the prepayment deficiency.")],
         directRow (active && special) "Amount subject to one of the listed provisions. Exclude the negligence penalty here.",
         directRow (active && high > 0) (if fuel then
            "Determine and collect as under §7670. Finality and review under §7710."
           else "Determine and collect as under §6481. Finality and review under §6561.") ]⟩
theorem at_last_day_and_other_penalties :
    let q := selectedSupplier
    (advanceCharges q).map PrepaymentCharge.earlyLate = some 4560000 ∧
    (advanceCharges {q with amounts := [⟨76000000,some ⟨2025,7,31⟩⟩]}).map PrepaymentCharge.negligentMissing = some 9500000 ∧
    (advanceCharges {q with amounts := [],alsoSubjectTo := ["7672"]}).map PrepaymentCharge.missed = some 5700000 ∧
    (advanceCharges selectedSales).map PrepaymentCharge.negligentMissing = some 315000 ∧
    (advanceCharges {selectedSales with amounts := [⟨2400000,some ⟨2025,6,24⟩⟩]}).map PrepaymentCharge.negligentShort = some 52500 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
