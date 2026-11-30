import TaxLaw.NonShareholderCapital
import TaxLaw.ReplacementAndRetainedBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CapitalReceipt where
  | property (pooled : BasisPool)
  | cash (contribution : MoneyCapital)
  deriving Repr, FromJson, ToJson
def asBasisPool : CapitalReceipt → Option BasisPool
  | .property p => some p | .cash _ => none
def asMoneyCapital : CapitalReceipt → Option MoneyCapital
  | .property _ => none | .cash x => some x
def acquisitionRows (q : CapitalReceipt) : List Finding :=
  let p := (asBasisPool q).getD ⟨[],0,false,false,0,0,false⟩
  let c := (asMoneyCapital q).getD ⟨⟨2025,1,1⟩,0,[],[],0,false,false⟩
  let yes := (asBasisPool q).any validBasisPool
  let money := (asMoneyCapital q).any validCashCapital
  let basis := basisOfSelected p
  let bought := adjustedCashBasis c
  let a := selectedLot p
  let outside := yes && a.rule == .otherContributor
  let s := a.nonrecourseAlsoSecuredOutside
  let debt := yes && s.any (ratableDebt a)
  let entry := yes && importFraction a > 0
  let reset := entry && importApplied p
  let loss := yes && duplicateLoss p > 0
  let elect := loss && p.irrevocableElectionByBoth
  let cut := loss && !elect
  let assigned := assetReduction p
  [[clause yes False (.rationalDollars basis.1 basis.2),
    clause (¬yes ∧ ¬money) False (.review "Verify acquisition scope, all properties and partner shares, gain, matching election and holdings.")],
   amountIf (yes && a.rule == .controlled) a.oldBasis,
   [clause (yes ∧ a.rule = .shareholderContribution) False (.dollars a.oldBasis),
    clause (money ∨ outside) False (.instruction "Apply the nonshareholder capital rules.")],
   amountIf (yes && carry362a a && !outside) (initialBasis362 a),
   [clause (yes ∧ carry362b a) False (.dollars (initialBasis362 a)),
    clause (a.rule = .reorganization ∧ ¬carry362b a) False (.instruction "The acquired security falls outside §362(b).")],
   amountIf outside a.market,instructionIf outside "Acquired as a contribution to capital.",
   instructionIf outside "Contributor does not act as a shareholder.",amountIf outside 0,
   amountIf money c.amount,instructionIf money "Cash capital contribution.",
   instructionIf money "Contributor does not act as a shareholder.",
   [clause money False (.dollars (min c.amount (purchaseBase c))),
    clause money False (.dollars (c.amount-purchaseBase c)),
    clause money False (.rationalDollars bought.1 bought.2)],
   amountIf (yes && !outside) (initialBasis362 a-(a.oldBasis+a.gainApartFromDebt)),
   instructionIf debt "Recompute liability gain from unadjusted relative market values.",
   amountIf (yes && s.isSome) a.assumedDebtGain,
   instructionIf (yes && s.any (·.noTaxOnGain)) "No person bears tax on this gain.",
   [clause debt False (.dollars ((s.map (deemedLiability a)).getD 0)),clause debt False (.dollars (debtGain362 a))],
   shareIf reset (a.market*importFraction a) 10000,
   instructionIf entry "Importation property.",
   instructionIf entry "The relevant gain or loss escapes subtitle A immediately before transfer.",
   instructionIf (yes && a.taxableAfter) "The acquirer is subject to subtitle A immediately afterwards.",
   shareIf (entry && a.untaxedPartnersBP.isSome) (initialBasis362 a * importFraction a) 10000,
   shareIf (yes && importApplied p) (netImport p.lots) 10000,
   instructionIf loss "Apply loss duplication separately for this transferor.",
   shareIf (yes && carry362a a) (postImport p a) 10000,shareIf loss (duplicateLoss p) 10000,
   amountIf cut (totalAssetValue p),shareIf cut assigned.1 assigned.2,
   instructionIf elect "Both parties elected to reduce stock basis.",amountIf elect 0,
   shareIf elect (shareAfterElection p) 10000,instructionIf elect "The timely, properly filed election is irrevocable."]

inductive CarryCase where
  | owner358 (x : ReplacementLot)
  | issuer362 (x : CapitalReceipt)
  deriving Repr, FromJson, ToJson
def exchangedBasisPlan : CarryCase → Plan Effect
  | .owner358 x => ⟨"US:358",replacementRows x⟩
  | .issuer362 x => ⟨"US:362",acquisitionRows x⟩
abbrev exchangedBasisRule := readPlan exchangedBasisPlan
theorem exchangedBasis_cases (k : String) (q : CarryCase) (v : Judgments Effect) :
    resolve (exchangedBasisRule k) q = some v ↔ permits (exchangedBasisRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
