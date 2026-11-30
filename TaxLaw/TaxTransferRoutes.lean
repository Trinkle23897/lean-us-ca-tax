import TaxLaw.FranchiseRightsAdministration
import TaxLaw.ElectronicRemit

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive Route where
  | stateDebit | payerCredit | federalWire | international | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure BankOrder where
  paperOrigin : Bool
  terminalPhoneComputerOrTape : Bool
  authorizesInstitutionToDebitOrCredit : Bool
  debitsPayerCreditsState : Bool
  route : Route
  reserveBankOrNachaAgreement : Bool
  handlesEntriesAndAuthorizesInterbankTransfers : Bool
  stateOriginatesThroughDesignatedDepositary : Bool
  payerOriginates : Bool
  throughOwnBank : Bool
  nationalSystemViaReserveBanks : Bool
  internationalSystem : Bool
  otherRoutesUnavailableForCause : Bool
  priorApproval : Bool
  deriving Repr, ToJson, FromJson
def transferInstruction (q : BankOrder) :=
  !q.paperOrigin && q.terminalPhoneComputerOrTape && q.authorizesInstitutionToDebitOrCredit
def clearinghouse (q : BankOrder) :=
  q.reserveBankOrNachaAgreement && q.handlesEntriesAndAuthorizesInterbankTransfers
def achDebit (q : BankOrder) :=
  q.route == .stateDebit && q.debitsPayerCreditsState && clearinghouse q &&
    q.stateOriginatesThroughDesignatedDepositary
def achCredit (q : BankOrder) :=
  q.route == .payerCredit && q.debitsPayerCreditsState && clearinghouse q && q.payerOriginates && q.throughOwnBank
def fedwire (q : BankOrder) :=
  q.route == .federalWire && q.debitsPayerCreditsState &&
    q.payerOriginates && q.nationalSystemViaReserveBanks
def wireAllowed (q : BankOrder) :=
  fedwire q && Merchants.validChannel (.fedwire q.otherRoutesUnavailableForCause q.priorApproval)
def internationalTransfer (q : BankOrder) :=
  q.route == .international && q.debitsPayerCreditsState &&
    q.payerOriginates && q.internationalSystem
def authorizedRoute (ftb : Bool) (q : BankOrder) :=
  transferInstruction q &&
    (achDebit q || achCredit q || wireAllowed q || (ftb && internationalTransfer q))
def transferDefinition (ref : String) (ftb : Bool) (q : BankOrder) : List (List (Norm Effect)) :=
  let eft := transferInstruction q
  let base := [
    [clause eft False (Effect.instruction "Electronic transfer of funds."),
     clause (authorizedRoute ftb q) False (.instruction ("Permitted transfer method for §" ++ ref ++ "."))],
    directRow (clearinghouse q) "Eligible automated clearinghouse.",
    directRow (eft && achDebit q) (if ftb then "State pays taxpayer's ACH debit banking costs."
                                  else "State pays the ACH debit banking costs."),
    directRow (eft && achCredit q) (if ftb then "State may charge its ACH credit banking costs to the taxpayer."
                                   else "Originator must pay ACH credit costs charged to the state."),
    [clause (eft && fedwire q) False (.instruction (if ftb
        then "Fedwire costs to payer and state may be charged to payer."
        else "Fedwire originator must pay banking costs charged to payer and state.")),
     clause (eft && fedwire q) (wireAllowed q)
        (.instruction "Wire requires prior approval and inability for cause to pay by ordinary authorized methods.")]]
  let international := directRow (eft && internationalTransfer q) "International funds transfer permitted."
  if ftb then base ++ [international] else base
def routeRows (src ref : String) (q : BankOrder) : Plan Effect :=
  ⟨src,transferDefinition ref false q⟩

def orderedDebit : BankOrder :=
  ⟨false,true,true,true,.stateDebit,true,true,true,false,false,false,false,false,false⟩
theorem payment_routes_differ :
    let wire := {orderedDebit with route := .international, payerOriginates := true, internationalSystem := true}
    authorizedRoute true wire ∧ authorizedRoute false wire = false ∧
    authorizedRoute true {wire with paperOrigin := true} = false := by decide +kernel

def transferDate (d : Merchants.BankDay) : Option Date := do
  guard (d.initiated.valid && d.nextBankingDay.valid && d.settled.valid &&
         d.initiated.stamp < d.nextBankingDay.stamp && d.initiated.stamp ≤ d.settled.stamp)
  return Merchants.deemed d
theorem settlement_boundary :
    transferDate ⟨⟨2025,7,18⟩,⟨2025,7,21⟩,⟨2025,7,21⟩⟩ = some ⟨2025,7,18⟩ ∧
    transferDate ⟨⟨2025,7,18⟩,⟨2025,7,21⟩,⟨2025,7,22⟩⟩ = some ⟨2025,7,22⟩ := by decide +kernel

end TaxLaw.StateProcedureLaw
