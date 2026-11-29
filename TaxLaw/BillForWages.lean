import TaxLaw.MailElection
namespace TaxLaw.Sections
open Lean
open California Returns
-- The statutory $10,000 gross-income test is reported alongside,
-- but does not replace, Pub. 17's $100,000 *taxable* income test.
-- Sole ordinary W-2 salary. No separate §6012(a)(1)(C)(i) case.
structure Letter where
  salary : Nat
  filed : Date
  demandMailed : Option Date
  creditedFederalPayments : Nat
  agency : AskIRS
  requested : Bool
  federalHolidays : List Date
  verifiedSimpleResidentNoPostponements : Bool
  deriving Repr,ToJson,FromJson
structure Account where
  income : Personal.Output
  section6014aIncomeRules : Bool
  eligiblePub17 : Bool
  secretaryComputesAndMails : Bool
  balance : Int
  nominal : Option Date
  due : Option Date
  deriving Repr,ToJson

def regularApril : Date := ⟨2026,4,15⟩
def assessLetter (q : Letter) (t : Personal.Output) (allowed : Bool) : Account :=
  let elected := q.requested && allowed
  let balance := t.federal.line.netTax - q.creditedFederalPayments
  let limit := if balance > 0 then payBy regularApril elected q.demandMailed else none
  ⟨t,mayOmitTax ⟨t.federal.audit.itemizing,false,true,q.salary,0,true,false⟩,allowed,elected,
    balance,limit,limit.bind (fun d => following d q.federalHolidays)⟩

theorem timing_only (q : Letter) (t : Personal.Output) (a b : Bool) :
    (assessLetter q t a).income = (assessLetter q t b).income ∧
    (assessLetter q t a).balance + q.creditedFederalPayments = t.federal.line.netTax ∧
    (q.requested → q.demandMailed = none → (assessLetter q t true).due = none) := by
  constructor
  · rfl
  constructor
  · simp [assessLetter]
  · intro h n; simp [assessLetter,h,n,payBy]

def wageBill (q : Letter) : Except String Account := do
  if !q.verifiedSimpleResidentNoPostponements || !q.filed.valid || q.filed.year != 2026 ||
     !q.federalHolidays.all Date.valid ||
     q.demandMailed.any (fun d => !d.valid || d.stamp < q.filed.stamp) then
    throw "Confirm W-2 salary only, records, unextended dates, chronological mailing and relevant legal holidays"
  let t ← Personal.calculate (Markets.pay q.salary)
  let us := t.federal
  let facts : TableReading.Facts := ⟨{},.single,us.line.taxableIncome,us.audit.itemizing,false⟩
  let yes := irs2025 q.agency facts && q.filed.stamp ≤ regularApril.stamp && us.line.amt == 0
  if q.demandMailed.isSome && !(q.requested && yes) then
    throw "No effective election for that notice"
  let account := assessLetter q t yes
  if account.nominal.isSome && account.due.isNone then throw "No confirmed open day"
  return account

def billSample (early : Bool) : Letter :=
  ⟨115749,⟨2026,1,30⟩,some (if early then ⟨2026,2,3⟩ else ⟨2026,4,23⟩),
    5000,⟨true,false,false,true,[]⟩,true,[⟨2026,5,25⟩],true⟩
def billAbove := {billSample false with salary := 115750,demandMailed := none}
end TaxLaw.Sections
