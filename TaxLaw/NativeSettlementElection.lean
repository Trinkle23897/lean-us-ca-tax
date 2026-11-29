import TaxLaw.EstateAndTrustExceptions
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Test one year starting with the trust's first year subject to
    §646(c). ANCSA statuses are facts. The permission test includes
    indirect dispositions but disregard a surrender solely for
    redemption or liquidation (§646(f)(3)). -/
structure NativeElection where
  ancsSettlementTrust : Bool
  timelyTrusteeStatementFirstReturn : Bool
  preventedOrTerminatedBeforeYear : Bool
  trustInterestFirstDisposalOutside7h : Bool
  interestSurrenderOnly : Bool
  sponsorStockDisposableOutside7h : Bool
  stockSurrenderOnly : Bool
  sponsorTransfersAfterFirstSuchPermission : Bool
  electionInForceImmediatelyBeforeEvent : Bool
  sponsorAdjustedEPAtClose : Nat
  assetsFMVAtEvent : Nat
  deriving Repr, ToJson, FromJson

def trustEvent (q : NativeElection) :=
  q.trustInterestFirstDisposalOutside7h && !q.interestSurrenderOnly
def transferEvent (q : NativeElection) :=
  q.sponsorStockDisposableOutside7h && !q.stockSurrenderOnly &&
    q.sponsorTransfersAfterFirstSuchPermission
def effective646 (q : NativeElection) :=
  q.ancsSettlementTrust && q.timelyTrusteeStatementFirstReturn &&
    !q.preventedOrTerminatedBeforeYear
def revoked646 (q : NativeElection) :=
  effective646 q && q.electionInForceImmediatelyBeforeEvent && (trustEvent q || transferEvent q)

structure NativeStatus where
  electingForYear : Bool
  ceaseFromFirstDay : Bool
  addDNI : Nat
  adjustedEP : Nat
  deriving DecidableEq, Repr, ToJson

def determine646 (ca : Bool) (q : NativeElection) : NativeStatus :=
  let stop := !ca && revoked646 q
  let addition := if stop then min q.sponsorAdjustedEPAtClose q.assetsFMVAtEvent else 0
  ⟨!ca && effective646 q && !trustEvent q && !stop,stop,
     addition,q.sponsorAdjustedEPAtClose-addition⟩

def Ends646 (x : NativeElection) :=
  effective646 x ∧ x.electionInForceImmediatelyBeforeEvent ∧
  ((x.trustInterestFirstDisposalOutside7h ∧ ¬x.interestSurrenderOnly) ∨
    (x.sponsorStockDisposableOutside7h ∧ ¬x.stockSurrenderOnly ∧
     x.sponsorTransfersAfterFirstSuchPermission))

theorem cancellation_and_shift (ca : Bool) (x : NativeElection) (s : NativeStatus) :
   some (determine646 ca x) = some s ↔
   (s.ceaseFromFirstDay ↔ ¬ca ∧ Ends646 x) ∧
   (s.electingForYear ↔ ¬ca ∧ effective646 x ∧ ¬trustEvent x ∧ ¬s.ceaseFromFirstDay) ∧
   (s.ceaseFromFirstDay → s.addDNI=min x.sponsorAdjustedEPAtClose x.assetsFMVAtEvent) ∧
   (¬s.ceaseFromFirstDay → s.addDNI=0) ∧
   s.addDNI + s.adjustedEP=x.sponsorAdjustedEPAtClose := by
  have h : revoked646 x ↔ Ends646 x := by simp [revoked646,trustEvent,transferEvent,Ends646,and_assoc]
  cases s
  simp [determine646,←h];grind

def alaskaElection (redeemed : Bool) : NativeElection :=
  ⟨true,true,false,true,redeemed,false,false,false,true,60000,45000⟩

theorem surrender_allowed :
    determine646 false (alaskaElection false) = ⟨false,true,45000,15000⟩ ∧
    determine646 false (alaskaElection true) = ⟨true,false,0,60000⟩ ∧
    determine646 true (alaskaElection false) = ⟨false,false,0,60000⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
