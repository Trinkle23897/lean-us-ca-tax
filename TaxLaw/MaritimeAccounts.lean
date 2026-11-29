import TaxLaw.ForeignRecovery
import TaxLaw.MerchantFund
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed
deriving instance Repr,ToJson,FromJson for Fund
deriving instance Repr,ToJson for Withdrawal
-- US dividend qualifies under §243 (rate from §243(a)(1)); on
-- either state ledger eligibility comes from RTC §24402. State
-- exempt interest is under the relevant part, not federal §103.
structure Deposit where
  qualifiedDividend : Nat
  exemptInterest : Nat
  deriving Repr,ToJson,FromJson
def capitalFor (j : Jurisdiction) (x : Deposit) :=
  creditedCapitalCents j x.qualifiedDividend x.exemptInterest
theorem credited_fund (j : Jurisdiction) (x : Deposit) (v : Nat) :
  some (capitalFor j x) = some v ↔
  v = 100*x.exemptInterest +
    (if j = .usPerson ∨ j = .usCorporation then 50*x.qualifiedDividend else 70*x.qualifiedDividend) := by
  cases j <;> simp [capitalFor,creditedCapitalCents,inState] <;> omega

structure InYear where
 fund : Fund
 corporation : Bool
 deriving Repr,ToJson,FromJson
def jurisdiction (state firm : Bool) : Jurisdiction :=
 if state then (if firm then .caCorporation else .caPerson)
 else (if firm then .usCorporation else .usPerson)
-- Rate comes from IRC §§1 or 11, RTC §§17041 or 23151.
-- Require the matching CA Part 10 or Part 11 question.
def allowedDraw (state : Option Bool) (x : InYear) : Option Withdrawal :=
 let f := x.fund
 if state.all (· == x.corporation) && established f then
  some (take (jurisdiction state.isSome x.corporation) f f.validAgreementAndQualifiedVesselAcquisition)
 else none
def marineEffect (state : Option Bool) (x : InYear) (v : Withdrawal) : Prop :=
 let f := x.fund
 let qualified := f.validAgreementAndQualifiedVesselAcquisition
 let r := f.highestApplicableRateBP
 let g := if state = none ∧ ¬x.corporation ∧ f.oneH then min 2000 r else r
 (state = none ∨ state = some x.corporation) ∧ f.noPrincipalPaymentOtherReliefOrOffset ∧
 f.draw ≤ f.balances.sum ∧ (¬qualified → f.draw ≤ f.balances.ordinary+f.balances.gain) ∧
 v.debited = charge f.balances f.draw qualified ∧
 if qualified then v.specialTaxBeforeInterest=0 ∧ v.reduceAssetBasis+v.debited.capital=f.draw
 else v.reduceAssetBasis=0 ∧
   v.specialTaxBeforeInterest=(v.debited.gain*g+v.debited.ordinary*r+5000)/10000
theorem individual_cap_US (state : Option Bool) (firm : Bool) :
 (jurisdiction state.isSome firm = .usPerson) ↔ state = none ∧ ¬firm := by
 cases state <;> cases firm <;> simp [jurisdiction]
theorem charge_and_tax (state : Option Bool) (x : InYear) (v : Withdrawal) :
  allowedDraw state x = some v ↔ marineEffect state x v := by
  have a : state.all (· == x.corporation) ↔ state = none ∨ state = some x.corporation := by
    cases state <;> simp
  have q := (draws_once x.fund.balances x.fund.draw x.fund.validAgreementAndQualifiedVesselAcquisition).1
  simp only [Ledger.sum] at q
  cases v;simp [allowedDraw,marineEffect,take,a,established,individual_cap_US,Ledger.sum];grind
-- From the due date in the deposit year until payment is due in
-- withdrawal year use (g)(4)'s jointly published interest only.
-- Output LIFO, special interest, ordinary interest and penalty
-- provisions suspended for this period (article starting sections).
structure Treasury where
 nonqualified : Bool
 researchDevelopmentDesign : Bool
 excessPrincipalUnderF4 : Bool
 old606recapture : Bool
 addedFromGainOrOrdinary : Bool
 deriving Repr,ToJson,FromJson
def maritimeOrder (ca : Bool) (x : Treasury) :=
 let lifo := x.nonqualified && (x.researchDevelopmentDesign || x.excessPrincipalUnderF4)
 (lifo,x.nonqualified && x.addedFromGainOrOrdinary && !lifo && !x.old606recapture,
  if x.nonqualified then some (if ca then (19101,19131) else (6601,6651)) else none)
theorem interest_and_principal (ca : Bool) (x : Treasury) (v : Bool × Bool × Option (Nat × Nat)) :
 some (maritimeOrder ca x) = some v ↔
 (v.1 = true ↔ x.nonqualified ∧ (x.researchDevelopmentDesign ∨ x.excessPrincipalUnderF4)) ∧
 (v.2.1 = true ↔ x.nonqualified ∧ x.addedFromGainOrOrdinary ∧ ¬v.1 ∧ ¬x.old606recapture) ∧
 (if x.nonqualified then v.2.2 = some (if ca then (19101,19131) else (6601,6651)) else v.2.2=none) := by
 rcases v with ⟨a,b,c⟩;simp [maritimeOrder];grind
def shipDeposit : Deposit := ⟨1000,500⟩
def draw6000 (corp ok : Bool) (rate : Nat) : InYear :=
 ⟨⟨⟨8000,3000,4000⟩,6000,ok,true,true,rate⟩,corp⟩
end TaxLaw.ReceiptsLaw
