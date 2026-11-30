import TaxLaw.TobaccoCreditSecurity
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure BondTerms where
  bondUnderPart : Bool
  suretyExercisesWithdrawalRight : Bool
  boardReceived : Option Date
  deriving Repr, ToJson, FromJson
def withdrawalOnReceipt (d : Date) :=
  Procedure.months {d with day := 1} (if d.day ≤ 15 then 1 else 2)
def withdrawalEffective (b : BondTerms) : Option Date := do
  let d ← b.boardReceived
  guard (b.bondUnderPart && b.suretyExercisesWithdrawalRight && d.valid)
  return withdrawalOnReceipt d
def bondWithdrawalRows (src : String) (q : BondTerms) : Plan Effect :=
  let d := withdrawalEffective q
  ⟨src,[[clause q.bondUnderPart False (.instruction "Every bond must substantially provide for withdrawal on the first day of the next month if the board receives notice by the 15th, or of the second following month if received later."),
         clause d.isSome False (.deadline (d.getD ⟨0,0,0⟩))]]⟩

structure TreasuryDeposit where
  accountUnderPart : Bool
  distributor : Bool
  boardCertificateReceivedCents : Option Nat
  depositorCashCents : Nat
  proceedsOfDepositedObligationsCents : Nat
  securityDepositedWithTreasurer : Bool
  saleForThisPurpose : Bool
  prevailingMarketCents : Option Nat
  privatePriceCents : Nat
  deriving Repr, ToJson, FromJson
def treasuryCanSell (q : TreasuryDeposit) :=
  q.securityDepositedWithTreasurer && q.saleForThisPurpose &&
    q.prevailingMarketCents.any (fun market => market ≤ q.privatePriceCents)
def availableToTreasurer (q : TreasuryDeposit) :=
  min (q.boardCertificateReceivedCents.getD 0)
      (q.depositorCashCents + q.proceedsOfDepositedObligationsCents)
def treasuryBondRows (src : String) (q : TreasuryDeposit) : Plan Effect :=
  let active := q.accountUnderPart && (src != "30146" || q.distributor)
  let received := active && q.boardCertificateReceivedCents.isSome
  let owed := q.boardCertificateReceivedCents.getD 0
  let covered := availableToTreasurer q
  ⟨src,[[clause received False (.instruction "The State Treasurer must pay the board the certified delinquency from this depositor's money or proceeds of its bonds or other obligations."),
         clause received False (.cents owed),clause received False (.cents covered),
         clause (received && covered < owed) False (.review "Deposits and proceeds on hand do not cover the full amount certified."),
         clause (active && treasuryCanSell q) False (.instruction "The Treasurer may sell the deposited securities privately at or above their prevailing market price.")]]⟩

inductive BondDefect where
  | none | canceled | void | impaired | unenforceable
  deriving Repr, DecidableEq, ToJson, FromJson
def basisForLicenseAction (d : BondDefect) :=
  [BondDefect.canceled,.void,.unenforceable].contains d
structure BondDiscipline where
  taxpayerUnderPart : Bool
  distributor : Bool
  defectAtAction : BondDefect
  unpaidTaxOrPenaltyAtActionCents : Nat
  otherDelinquentAtActionCents : Nat
  suspended30144 : Bool
  validReplacementBondFiled : Bool
  otherSecurity30141Provided : Bool
  paymentsAppliedCents : Nat
  petitionToHearSuspension : Bool
  notifiedOfHearingTimeAndPlace : Option Date
  deriving Repr, ToJson, FromJson
def unpaidAtSuspension (q : BondDiscipline) :=
  q.unpaidTaxOrPenaltyAtActionCents + q.otherDelinquentAtActionCents
def immediateSuspension (q : BondDiscipline) :=
  q.taxpayerUnderPart && q.distributor &&
    (basisForLicenseAction q.defectAtAction || unpaidAtSuspension q > 0)
def restoreDistributor (q : BondDiscipline) :=
  immediateSuspension q && q.suspended30144 &&
    (!basisForLicenseAction q.defectAtAction || q.validReplacementBondFiled || q.otherSecurity30141Provided) &&
    unpaidAtSuspension q ≤ q.paymentsAppliedCents
def notifyAlcoholControl (q : BondDiscipline) :=
  q.taxpayerUnderPart && (basisForLicenseAction q.defectAtAction || q.unpaidTaxOrPenaltyAtActionCents > 0)
def bondActionRows (src : String) (q : BondDiscipline) : Plan Effect :=
  let hearing := q.distributor && q.suspended30144 && q.petitionToHearSuspension
  let first := q.notifiedOfHearingTimeAndPlace.bind (fun d =>
    if d.valid then some (California.Statute.plusDays 5 d) else none)
  ⟨src,[if src == "32107" then directRow (notifyAlcoholControl q)
     "Board must give written notice of the bond failure or unpaid taxes or penalties to the Department of Alcoholic Beverage Control."
    else [clause (immediateSuspension q) False (.instruction "May suspend the distributor license without prior notice."),
          clause (restoreDistributor q) False (.instruction "Reinstate the license once the applicable bond or payment ground is cured."),
          clause hearing False (.instruction "Grant a hearing after five days' notice of its time and place."),
          clause (hearing && first.isSome) False (.deadline (first.getD ⟨0,0,0⟩))]]⟩
def disciplineExample : BondDiscipline :=
  ⟨true,true,.canceled,100,0,true,false,true,100,true,some ⟨2025,1,8⟩⟩
def treasuryExample : TreasuryDeposit :=
  ⟨true,true,some 13000,10000,2000,true,true,some 1000,1000⟩
theorem withdrawal_midmonth_boundary :
    withdrawalOnReceipt ⟨2025,12,15⟩ = ⟨2026,1,1⟩ ∧
    withdrawalOnReceipt ⟨2025,12,16⟩ = ⟨2026,2,1⟩ ∧
    withdrawalEffective ⟨true,true,none⟩ = none := by decide +kernel
theorem treasury_sale_and_balance :
    treasuryCanSell treasuryExample ∧
    !treasuryCanSell {treasuryExample with privatePriceCents := 999} ∧
    availableToTreasurer treasuryExample = 12000 := by decide +kernel
theorem disciplinary_grounds_differ :
    let q := {disciplineExample with defectAtAction := .impaired,unpaidTaxOrPenaltyAtActionCents := 0,otherDelinquentAtActionCents := 1}
    immediateSuspension q ∧ !notifyAlcoholControl q ∧ restoreDistributor disciplineExample ∧
    !restoreDistributor {disciplineExample with paymentsAppliedCents := 99} := by decide +kernel
end TaxLaw.StateProcedureLaw
