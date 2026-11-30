import TaxLaw.InvalidDistrictPurchases
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure CountyRollback where
  levy : ChallengedLevy
  transactionInLevyJurisdiction : Bool
  residenceOrPlaceOfBusinessInCounty : Bool
  mustReportAndPaySales : Bool
  mustReportAndPayOrCollectUse : Bool
  due : Date
  boardAuthorizesFrom : Option Date
  boardNotifiesTerminationFrom : Option Date
  boardFindsInsufficientForFullNextQuarter : Bool
  lawfullyEffectivePPM : Nat
  reportedBaseCents : Nat
  unreportedBaseCents : Nat
  creditClaimed : Bool
  useReceipt6202Cents : Option Nat
  actualRemittanceCents : Nat
  deriving Repr, ToJson, FromJson
def rollbackEligibility (r : CountyRollback) :=
  chapterFourAccount r.levy && r.transactionInLevyJurisdiction &&
    ((r.residenceOrPlaceOfBusinessInCounty && r.mustReportAndPaySales) ||
       r.mustReportAndPayOrCollectUse)
def creditOpening (r : CountyRollback) :=
  Local.firstCredit (chapterFourWindow r.levy).finalXIIIA4UnconstitutionalNonappealable
def rollbackPeriod (r : CountyRollback) :=
  r.due.valid && civilDay (creditOpening r) ≤ civilDay r.due &&
    r.boardAuthorizesFrom.any (fun d => d.valid && civilDay d ≤ civilDay r.due) &&
    !r.boardNotifiesTerminationFrom.any (fun d => !d.valid || civilDay d ≤ civilDay r.due)
def rollbackAllowed (r : CountyRollback) :=
  rollbackEligibility r && rollbackPeriod r && r.lawfullyEffectivePPM ≥ 7500
-- CDTFA Annotation 805.0167. The credit reduces the lawful rate
-- by 0.75 percentage points. Retain the full rate on the return.
def levyAtRate (base ppm : Nat) : Rat := ((base*ppm : Nat) : Rat)/1000000
def reportNetUnderCredit (r : CountyRollback) :=
  levyAtRate r.reportedBaseCents (r.lawfullyEffectivePPM-7500)
def rollbackRows (key : String) (r : CountyRollback) : Plan RegionalEffect :=
  let eligible := rollbackEligibility r
  let active := rollbackAllowed r
  let claimed := active && r.creditClaimed
  let paid := reportNetUnderCredit r
  let receipt := r.mustReportAndPayOrCollectUse && r.useReceipt6202Cents == some r.actualRemittanceCents &&
    (r.actualRemittanceCents : Rat) == paid
  ⟨key,[
    regionalRow eligible "Eligible to claim the county's unconstitutional-tax credit when operative.",
    [clause active False (regionalMoney (levyAtRate r.reportedBaseCents r.lawfullyEffectivePPM)),
     clause active False (regionalMoney (levyAtRate r.reportedBaseCents 7500)),
     clause active False (.instruction "Report at lawful rates and claim the credit under Board rules.")],
    [clause claimed False (regionalMoney paid),
     clause claimed False (.instruction "Remit the net reported amount. Reported amounts withheld as credit are deemed paid in full."),
     clause (active && r.unreportedBaseCents > 0) False
       (regionalMoney (levyAtRate r.unreportedBaseCents r.lawfullyEffectivePPM)),
     clause (active && r.unreportedBaseCents > 0) False
       (regionalMoney (levyAtRate r.unreportedBaseCents 7500)),
     clause (active && r.unreportedBaseCents > 0) False
       (.instruction "Unreported amounts remain assessable. Pay the assessment's credit portion from the reserve.")],
    [clause active False (regionalMoney paid),
     clause active False (.instruction "Cap sales-tax reimbursement and use-tax collection at the required net amount."),
     clause (claimed && receipt) False (.instruction "§6202 receipt for the amount remitted discharges the purchaser at the full rate.")],
    [clause eligible False (.begins (creditOpening r)),
     clause active False (.instruction "Board notice permits claiming the credit on taxes due.")],
    [clause (eligible && r.boardFindsInsufficientForFullNextQuarter) False
       (.instruction "Terminate by notice when the fund cannot cover another full quarter."),
     clause active False (.instruction "Continue credit on returns until notified of termination.")]]⟩
def rollbackExample : CountyRollback :=
  ⟨unconstitutionalExample,true,true,false,true,⟨2025,7,1⟩,some ⟨2025,7,1⟩,
    none,true,77500,100000,20000,true,some 7000,7000⟩
theorem rollback_rate_and_end_notice :
    rollbackAllowed rollbackExample ∧ creditOpening rollbackExample = ⟨2025,7,1⟩ ∧
    regionalMoney (reportNetUnderCredit rollbackExample) = .cents 7000 ∧
    ¬rollbackAllowed {rollbackExample with boardNotifiesTerminationFrom := some ⟨2025,7,1⟩} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
