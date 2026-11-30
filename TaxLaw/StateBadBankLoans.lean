import TaxLaw.CompanyBusinessTests
import TaxLaw.WorthlessnessChoice

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open DamageLaw

structure LenderYear where
  year : Nat := 2025
  loan : GivenDebt
  disposition : LoanSale
  shares : Option OtherBank := none
  separateAllowableLoss165 : Nat := 0
  history : Option Financial.History := none
  reserveApproved : Bool := false
  barredReserve585OrS : Bool := false
  changeRequired2002 : Bool := false
  formerReserveOnLastPre2002Year : Option Nat := none
  endFirstNewYear : Option California.Date := none
  largeOrIneligibleFinancialAtTransition : Bool := false
  deriving Repr, ToJson, FromJson

/-- None leaves a pending agency decision, incomplete reserve history or
    a security referred to a separate loss computation. -/
def stateLoanClaim (x : LenderYear) : Option Nat := do
  let p := x.loan
  if x.year < 1990 || !p.entry.corporate then return ← none
  if p.deductionByReserveMethod then
    if x.year < 2002 || !p.entry.stateFinancialUnder24348 then return ← none
    if x.barredReserve585OrS then return 0
    let h ← x.history
    if Financial.large h || !Financial.institution h.charter then return 0
    if !x.reserveApproved || !Financial.bankHistory h then return ← none
    return Financial.allowed h
  let (kind,dollars) := badLoan true p
  if kind == .agencyApprovalRequired || kind == .refer165g582 then return ← none
  return dollars

def otherLossRows (x : LenderYear) : List Finding :=
  let active := x.year ≥ 1990 && x.loan.entry.corporate
  let sales := x.disposition
  let edge := sales.bankExceptForeignStatus && sales.watersEdge
  [instructionIf active "Apply the changes for tax years beginning in 1990 or later.",
   amountIf active x.separateAllowableLoss165,
   instructionIf active (if x.loan.entry.stateFinancialUnder24348 then
     "Determine the loan deduction under §24348." else "Apply §166.") ++
     optionalAmount (stateLoanClaim x),
   instructionIf (active && bankDisposition true sales) "§582(c) disposition is ordinary." ++
     instructionIf (active && (x.shares.bind bankShares) == some true) "Bank directly owns at least 80% of each class. Apply §582(b)." ++
     instructionIf (active && x.loan.bank582a) "Use bad debt treatment for bank securities under §582(a).",
   instructionIf (active && edge) "Apply the foreign bank ECI restriction." ++
     instructionIf (active && sales.bankExceptForeignStatus && !edge) "Worldwide election displaces the foreign-bank limitation."]

def changedReserves (x : LenderYear) : Option Nat := do
  if x.year < 2002 || !x.changeRequired2002 then return ← none
  let n ← x.formerReserveOnLastPre2002Year
  return if x.largeOrIneligibleFinancialAtTransition then n else 0

def bankLossRows (x : LenderYear) : List Finding :=
  let p := x.loan
  let direct := !p.deductionByReserveMethod
  let now := x.year ≥ 2002
  let applicable := p.entry.corporate && p.entry.stateFinancialUnder24348 && now
  let claim := if applicable then stateLoanClaim x else none
  let result := fun (applies : Bool) => optionalAmount (if applies then claim else none)
  let excess := changedReserves x
  let change := excess.isSome
  let n := excess.getD 0
  let closing := x.endFirstNewYear.filter (fun d => change && d.valid && d.year ≥ 2002)
  [result true ++ reviewIf (applicable && claim.isNone) "Verify FTB approval, §585 eligibility and history, and any referred security.",
   result (direct && p.entry.becameWhollyWorthless),
   result (!direct) ++ instructionIf (applicable && !direct) "Only an approved §581 bank reserve addition under §585 replaces direct write-offs.",
   amountIf (applicable && direct) (revisedDebt true p).chargedOffThisYear ++
     result (direct && !p.entry.becameWhollyWorthless) ++
     instructionIf (applicable && p.earlierClaimToPartAllowedInCA) "Exclude all prior charge-offs of this debt, including unclaimed portions.",
   instructionIf now "Apply the 2002 amendments.",
   instructionIf change "Mandatory change of pre-2002 reserves also reaches combined group members.",
   instructionIf change "Change of accounting method.",
   instructionIf change "Institution initiated.",
   instructionIf change "FTB consent deemed given.",
   instructionIf change "Apply Article 6 of Chapter 13 to the net adjustment.",
   shareIf change n 2,
   optionalDate closing ++ reviewIf (change && closing.isNone) "Supply the close of the first taxable year beginning from 2002.",
   instructionIf change "Reduce the unrecognized half to zero." ++ shareIf change n 2,
   amountIf (change && x.largeOrIneligibleFinancialAtTransition) n,
   amountIf (change && !x.largeOrIneligibleFinancialAtTransition) 0,
   instructionIf (applicable && direct) "Unused excess reserves never reduce the direct deduction." ++ result direct]

def bankDebtCA : LenderYear :=
  { loan := bankNote true, disposition := overseasBank false }
def smallBankReserveCA (assets : Nat) : LenderYear :=
  { bankDebtCA with
    loan := {bankDebtCA.loan with deductionByReserveMethod := true}
    reserveApproved := true
    history := some (Financial.loanBook assets).loans }
def largeBankConversionCA : LenderYear :=
  { bankDebtCA with
    year := 2002, changeRequired2002 := true, largeOrIneligibleFinancialAtTransition := true
    formerReserveOnLastPre2002Year := some 73001, endFirstNewYear := some ⟨2002,12,31⟩ }

theorem excess_reserve_never_offsets_direct (x : LenderYear) (n : Option Nat) :
    stateLoanClaim {x with formerReserveOnLastPre2002Year := n} = stateLoanClaim x := by rfl

theorem addition_or_chargeoff :
    stateLoanClaim (smallBankReserveCA 500000000) = some 30000 ∧
    stateLoanClaim (smallBankReserveCA 500000001) = some 0 ∧
    changedReserves largeBankConversionCA = some 73001 ∧
    stateLoanClaim largeBankConversionCA = some 5000 ∧
    (badLoan false largeBankConversionCA.loan).2 = 25000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
