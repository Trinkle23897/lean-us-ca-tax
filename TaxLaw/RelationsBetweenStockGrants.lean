import TaxLaw.StatutoryOptionsAndPurchasePlans
import TaxLaw.StockTreatmentAtTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open MinimumLaw EmployeeStock

structure EmployeeOptionHistory where
  substitute : Substitution
  parent : Chain
  subsidiary : Chain
  assignment : TransferFacts
  ownershipTest : Ownership
  dates : OptionDates
  amendment : Change
  valueAtOriginalGrant : Nat
  intervening : List Nat
  atLatestChange : Nat
  deriving Repr, FromJson, ToJson

/-- A substitution label alone cannot waive the statutory comparison. -/
def employeeOptionRestarts (z : EmployeeOptionHistory) : Option Bool := do
  let a := z.amendment
  if !a.solelyUnder424a then return restart a
  let ok ← legalSubstitution z.substitute
  return if ok then restart a else true

def changeOfStockOptionRows (x : EmployeeOptionHistory) : List Finding :=
  let s := x.substitute
  let c := x.amendment
  let newGrant := employeeOptionRestarts x
  let proper := legalSubstitution s
  let dates := originalDates x.dates
  let t := x.assignment
  let transfer := sharesDisposed t
  let kind := t.kind
  let transferred := fun (b : Bool) => countIf (b && transfer.isSome) ((transfer.map (·.under424)).getD 0)
  let tender := kind == .specifiedExchange && t.tenderedForIncentiveOptionBeforeHoldingPeriod
  let spouse := kind == .spouse1041
  let owner := x.ownershipTest
  let price := t.source == .purchase && newGrant == some true
  [instructionIf (proper == some true) "Qualifying corporate transaction substitution or assumption." ++ reviewIf proper.isNone "Resolve package values and comparable exchange.",
   balanceIf proper.isSome (difference s.replaced) ++ balanceIf proper.isSome (difference s.newOption),
   instructionIf s.additionalBenefits "Additional benefits bar substituted treatment.",
   instructionIf s.byEligibleCorporationBecauseOfCorporateTransaction "Test group at transaction date.",
   optionalDate (dates.map Prod.fst) ++ optionalDate (dates.map Prod.snd),
   transferred true,
   transferred (kind == .inheritance),
   transferred (kind == .specifiedExchange),
   transferred (kind == .pledge),
   transferred (kind == .jointSurvivorshipCreated || kind == .jointEnded),
   instructionIf tender "Exchange protection overridden.",
   instructionIf tender "Statutory shares tendered for incentive exercise.",
   instructionIf tender "Holding period incomplete before tender.",
   transferred tender,
   instructionIf tender "Includes incentive and employee purchase plans.",
   instructionIf spouse "§1041(a) spousal transfer.",
   transferred spouse,
   instructionIf spouse "Application continues with transferee.",
   ratioIf true (attributed owner) 10000 ++ ratioIf true (postGrant owner) 10000,
   ratioIf true owner.siblingsSpouseAncestorsLinealBP 10000,
   ratioIf true owner.indirectEntitiesBP 10000,
   instructionIf (linked x.parent) "Unbroken voting chain toward employer. At least half at each link.",
   instructionIf (linked x.subsidiary) "Unbroken voting chain from employer. At least half at each link.",
   instructionIf (x.parent.purpose == .continuousEmployment || x.subsidiary.purpose == .continuousEmployment) "Test grantor or assuming or issuing corporation as anchor.",
   instructionIf (newGrant == some true) "Treat amendment as new grant.",
   amountIf price (modifiedPrice x.valueAtOriginalGrant (x.atLatestChange::x.intervening)),
   amountIf price x.valueAtOriginalGrant,
   amountIf price x.atLatestChange,
   amountIf (price && !x.intervening.isEmpty) (modifiedPrice 0 x.intervening),
   instructionIf (newGrant == some true && c.givesAdditionalBenefits) "Modification confers additional benefits.",
   instructionIf (c.solelyUnder424a && proper == some true) "Qualifying substitution alone permitted.",
   instructionIf c.solelyToSatisfy423b9 "§423(b)(9) conformity alone permitted.",
   instructionIf c.solelyAcceleratesPartNotImmediatelyExercisable "Earlier exercise alone permitted if initially restricted.",
   dateIf x.dates.grantIgnoringShareholderApproval.valid x.dates.grantIgnoringShareholderApproval,
   instructionIf true "See §6039 statutory option reporting."]

def renewalOfShares (price : Nat) : EmployeeOptionHistory :=
  let a : Chain := ⟨.assumptionOrSubstitution,.employer,true,true,[5000]⟩
  ⟨changedStrike price,a,a,⟨.purchase,.specifiedExchange,100,0,true,false,false⟩,
    ⟨300,80,110,10⟩,keptDates,⟨false,true,true,false,false⟩,40,[90],80⟩

theorem substitution_price_floor :
    employeeOptionRestarts (renewalOfShares 39) = some true ∧
    employeeOptionRestarts (renewalOfShares 40) = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
