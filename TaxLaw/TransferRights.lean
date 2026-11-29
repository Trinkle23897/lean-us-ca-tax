import TaxLaw.OriginalStock

namespace TaxLaw.Markets
open Lean SourceReading

-- Fractions of value, profits and voting power need separate attribution.
structure Fraction where
  owned : Nat
  total : Nat
  deriving Repr, ToJson, FromJson
def Fraction.valid (x : Fraction) := x.total > 0 && x.owned ≤ x.total
def Fraction.majority (x : Fraction) := x.valid && 2*x.owned > x.total
inductive Relation where
  | corporation (value : Fraction)
  | partnership (capital profits : Fraction)
  | entity267b3_10_11_12
  | beneficiaryOrSpouse (remoteContingent : Bool)
  | executorBeneficiary (satisfiesPecuniaryBequest : Bool)
  | employerOrRelatedAndControlled419eFund
  deriving Repr, ToJson, FromJson
def connected : Relation → Bool
  | .corporation v => v.majority
  | .partnership c p => c.majority || p.majority
  | .beneficiaryOrSpouse remote | .executorBeneficiary remote => !remote
  | _ => true
def validated : Relation → Bool
  | .corporation v => v.valid
  | .partnership c p => c.valid && p.valid
  | _ => true
structure Transfer where
  directOrIndirectSaleOrExchange : Bool
  depreciableToBuyer : Bool
  patentApplication : Bool
  linksAfterAttribution : List Relation
  deriving Repr, ToJson, FromJson
def converts (p : Transfer) :=
  p.directOrIndirectSaleOrExchange && (p.depreciableToBuyer || p.patentApplication) &&
  p.linksAfterAttribution.any connected
def relatedSales : Article "US:1239" :=
  ⟨direct (fun x : Transfer × Int => converts x.1 && x.1.linksAfterAttribution.all validated && x.2 > 0)
          (fun x => ({ordinary := x.2} : Entry))⟩
def intellectualRights : Article "US:1249" :=
  ⟨direct (fun x : Bool × Bool × Fraction × Int =>
     -- US person selling specified rights to a foreign corporation.
     -- But for §1249 the gain would be capital or §1231. Apply §958.
     x.1 && x.2.1 && x.2.2.1.majority && x.2.2.2 > 0)
     (fun x => ({ordinary := x.2.2.2} : Entry))⟩
theorem exact_half_excluded (v : Fraction) (h : 2*v.owned = v.total) :
    v.majority = false := by simp [Fraction.majority,h]

inductive Termination where
  | lessee | goodsDistributor (substantialCapital : Bool) | other
def exchangeProceeds (t : Termination) : Bool :=
  match t with
  | .lessee => true
  | .goodsDistributor b => b
  | .other => false
-- The effect is exchange proceeds. No inference of capital character.
def cancellation : Article "US:1241" :=
  ⟨direct (fun x : Termination × Nat => exchangeProceeds x.1) (fun x => x.2)⟩
theorem agreement_iff (b : Bool) (s : Subject Nat) :
    applyWhen s (exchangeProceeds (.goodsDistributor b)) s.facts = .effect s.facts ↔
        s.governing = some true ∧ b = true := (requires_basis s b s.facts).1

inductive Retained where
  | disapproveAssignment | terminateAtWill | quality | exclusiveSalesOrAdvertising
  | substantiallyAllPurchases | substantialVariableProceeds | otherSignificant
structure License where
  franchiseTrademarkOrTradeName : Bool
  transferIncludingRenewal : Bool
  retained : List Retained
  contingentOnProductivityUseOrDisposition : Bool
  annualIncludingOptionsAndExpectedRenewals : Bool
  similarAmountOrFixedFormula : Bool
  paymentThisYear : Nat
structure LicenseEffect where
  capitalAssetTreatmentBarred : Bool
  deductible162 : Nat
  toCapitalAccount : Nat
def licenseEffect (x : License) : LicenseEffect :=
  let c := x.contingentOnProductivityUseOrDisposition
  let d := if c && x.annualIncludingOptionsAndExpectedRenewals && x.similarAmountOrFixedFormula
           then x.paymentThisYear else 0
  ⟨c || !x.retained.isEmpty,d,x.paymentThisYear-d⟩
def franchise : Article "US:1253" :=
  ⟨direct (fun x : License => x.franchiseTrademarkOrTradeName && x.transferIncludingRenewal) licenseEffect⟩
theorem license_tax_sides (q : License) :
    (licenseEffect q).deductible162+(licenseEffect q).toCapitalAccount = q.paymentThisYear ∧
    ((licenseEffect q).deductible162 > 0 → (licenseEffect q).capitalAssetTreatmentBarred) := by
  unfold licenseEffect; grind

end TaxLaw.Markets
