import TaxLaw.ElectiveBusinessTax
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure ElectiveTaxPayments where
  annual : PteLedger.Annual
  nonbusinessDates : List Date := []
  verifiedFirstPostponement : Option Date := none
  verifiedPaymentPostponement : Option Date := none
  otherElectiveTaxPaidByBalanceDateCents : Option Nat := none
  regulationNecessary : Bool := false
  regulationAppropriate : Bool := false
  rulePrescribedUnderPart : Bool := false
  deriving Repr, ToJson, FromJson
def ptePaymentDate (x : ElectiveTaxPayments) (june : Bool) : Option Date := do
  let p := x.annual.period
  guard (p.first.valid && p.last.valid && x.nonbusinessDates.all Date.valid)
  guard (!june || PteLedger.firstDue p)
  let nominal := if june then
    if PteLedger.during p (PteLedger.june p.first.year) then PteLedger.june p.first.year
    else PteLedger.june p.last.year
    else Returns.fifteenth p.last 3
  let due ← Returns.following nominal x.nonbusinessDates
  let checked := if june then x.verifiedFirstPostponement else x.verifiedPaymentPostponement
  guard (checked.all (fun d => d.valid && due.stamp ≤ d.stamp))
  return checked.getD due
def installmentTerms (active : Bool) (day : Option Date) (cents : Nat) : List (Norm Effect) :=
  [clause (active && day.isSome) False (.deadline (day.getD ⟨1,1,1⟩)),
   clause active False (.cents cents),
   clause (active && day.isNone) False (.review "Verify the filing calendar, holidays and any payment postponement.")]
def electionDepositRows (src : String) (x : ElectiveTaxPayments) : Plan Effect :=
  let q := x.annual
  let later := src == "19914"
  let tax := businessElection later q
  let candidate := tax.isSome && PassThrough.entityEligible q.facts
  let elected := tax.any (·.bindingElection)
  let initial := candidate && PteLedger.firstDue q.period
  let required := (tax.map (·.firstCents)).getD 0
  let missing := (tax.map (·.unpaidFirstCents)).getD 0
  let balance := 100*(tax.map (·.originalDueBalance)).getD 0
  let short := x.otherElectiveTaxPaidByBalanceDateCents.map (balance-·)
  let paid := directRow candidate "Apply the annual elective payment schedule." ++ entityReview later tax.isSome q
  let first := directRow initial "The greater of $1,000 and half of prior-year elective tax paid is required by the June deadline." ++
    installmentTerms initial (ptePaymentDate x true) required ++
    [clause (initial && missing > 0) False (.instruction "Amount below the required prepayment."),
     clause (initial && missing > 0) False (.cents missing)]
  let final := fun (yes : Bool) =>
    directRow (yes && elected) "Remaining tax after timely first payments. Original payment deadline excludes filing extensions." ++
    installmentTerms (yes && elected) (ptePaymentDate x false) balance ++
    [clause (yes && elected && short.isSome) False (.instruction "Unpaid at the balance deadline after subsequent payments."),
     clause (yes && elected && short.isSome) False (.cents (short.getD 0))]
  let staged := candidate && q.period.first.year ≥ 2022
  let authority := PteLedger.ftbRules x.regulationNecessary x.regulationAppropriate x.rulePrescribedUnderPart
  let schedule := if later then [paid,first,final true,
    directRow candidate "Even a missing or deficient first or balance payment permits election on a timely original return." ++
      directRow (elected && missing > 0) "Apply section 17052.11's qualified taxpayer credit adjustment for the June shortfall.",
    directRow candidate "Use FTB-prescribed form and manner for all payments."]
    else [paid,final (q.period.first.year == 2021),directRow staged "Apply the 2022–2025 installment rules.",
       first,final staged,directRow (initial && missing > 0) "Failure to make the required prescribed first payment bars this year's election."]
  ⟨src,schedule ++ [
    directRow (entityLawConfirmed later q) "Continue filing duties under Parts 10, 10.2 and 11.",
    directRow authority.1 "FTB may adopt necessary or appropriate implementing regulations.",
    directRow authority.2 "The APA chapter does not govern FTB regulations, rules, guidelines or procedures prescribed under this part."]⟩
def entityPaymentCase (later : Bool) : ElectiveTaxPayments :=
  { annual := pteEntityCase later, otherElectiveTaxPaidByBalanceDateCents := some 0, regulationAppropriate := true }
set_option maxRecDepth 5000 in
theorem adjusted_election_deadlines :
    let x := entityPaymentCase false
    ptePaymentDate x true = some ⟨2025,6,16⟩ ∧ ptePaymentDate x false = some ⟨2026,3,16⟩ ∧
    ptePaymentDate {x with annual := PteLedger.periodCase 2025 7 1 true 1000} true = some ⟨2026,6,15⟩ ∧
    ptePaymentDate {x with annual := PteLedger.periodCase 2025 6 16 false 0} true = none ∧
    ptePaymentDate {x with annual := PteLedger.periodCase 2021 1 1 false 0} true = none := by decide +kernel
end TaxLaw.StateProcedureLaw
