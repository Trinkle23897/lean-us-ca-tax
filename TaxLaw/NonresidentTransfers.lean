import TaxLaw.ForeignEstateAssets
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

def nonresidentTax (n prior : Nat) (service : Bool) := taxAt service (n+prior) - taxAt service prior
def taxNoncitizen : Article "US:2101" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat × Bool => q.1 && !q.2.1)
      (fun (_,_,n,p,s) => nonresidentTax n p s)⟩
inductive CreditNA where | usual | citizen2209 | proportionalUnderTreaty (applicableCents : Nat)
  deriving Repr, ToJson, FromJson
def maximumNA (y : CreditNA) (here everywhere : Nat) := match y with
  | .usual => 1300000
  | .citizen2209 => max 1300000 (DRD.ratio here everywhere 4680000)
  | .proportionalUnderTreaty n => DRD.ratio here everywhere n
def allowanceNA (y : CreditNA) (here world earlierCents tax : Nat) :=
  min tax (maximumNA y here world-earlierCents)
def thresholdCredit : Article "US:2102" :=
  ⟨direct (fun q : CreditNA × Nat × Nat × Nat × Nat => q.2.1 ≤ q.2.2.1 && q.2.2.1 > 0)
      (fun (k,g,w,c,t) => allowanceNA k g w c t)⟩
structure ExpenseNA where
  worldwideReported : Bool
  generalWorldwide : Nat
  permittedCharityAndCharitableClaims : Nat
  maritalUS : Nat
  deathTaxPaidToStates : Nat
  stateTaxedPropertyHere : Nat
  deriving Repr, ToJson, FromJson
def removalNA (q : ExpenseNA) (v world : Nat) :=
  let common := if q.worldwideReported then
      DRD.ratio v world q.generalWorldwide+q.permittedCharityAndCharitableClaims else 0
  common+q.maritalUS+DRD.ratio q.stateTaxedPropertyHere v q.deathTaxPaidToStates
def narrowerBase : Article "US:2106" :=
  ⟨direct (fun t : ExpenseNA × Nat × Nat => t.1.stateTaxedPropertyHere ≤ t.2.1 && t.2.1 ≤ t.2.2)
      (fun (q,g,w) => g-removalNA q g w)⟩
theorem foreign_disclosure (z : ExpenseNA) (gross world : Nat) (h : !z.worldwideReported) :
    removalNA z gross world =
       z.maritalUS+DRD.ratio z.stateTaxedPropertyHere gross z.deathTaxPaidToStates := by
  simp [removalNA,Bool.eq_false_iff.mpr (by simpa using h : ¬z.worldwideReported = true)]

structure GiftScope where
  individual : Bool
  noncitizenNondomiciliary : Bool
  governedBy877b : Bool
  intangible : Bool
  situatedUS : Bool
  usIssuedStockOrDebt : Bool
  excluded527OrExempt501c456ForUse : Bool
def deemedSitus (q : GiftScope) := q.situatedUS || (q.governedBy877b && q.usIssuedStockOrDebt)
def reaches (q : GiftScope) :=
  q.individual && !q.excluded527OrExempt501c456ForUse &&
     (!q.noncitizenNondomiciliary || (deemedSitus q && (!q.intangible || q.governedBy877b)))
def reachGift : Article "US:2511" := ⟨direct GiftScope.individual reaches⟩
def restrictedGift : Article "US:2501" :=
  ⟨direct (fun x : GiftScope × Nat × Nat => reaches x.1)
    (fun (p,giftTaxCents,foreignGiftTaxPaidCents) =>
       if p.noncitizenNondomiciliary && p.intangible && p.governedBy877b
       then giftTaxCents-foreignGiftTaxPaidCents else giftTaxCents)⟩
theorem shares_life_death (v : Nat) :
    reaches ⟨true,true,false,true,true,true,false⟩ = false ∧ situated ⟨v,.shares true⟩ = v := ⟨rfl,rfl⟩
end TaxLaw.Succession
