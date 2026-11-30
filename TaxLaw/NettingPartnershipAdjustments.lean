import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnershipAuditElection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- One legally determined subgroup and tax-rate class per ledger. Income
-- increases, deduction decreases and credit decreases all enter positively.
-- A credit adjustment is already a tax amount, so no income rate applies.
structure LedgerItem where
  deltaCents : Int
  reallocation : Bool
  limitedIfNegative : Bool
  irsAllowsLimitedOffset : Bool
  deriving Repr,ToJson,FromJson

def nettablePart (a : LedgerItem) : Int :=
  if a.deltaCents<0 && (a.reallocation || (a.limitedIfNegative && !a.irsAllowsLimitedOffset))
    then 0 else a.deltaCents

structure SettlementProof where
  returnsIncludingAttributeYears : Bool
  isOnlyAARorTrackingReport : Bool
  allItemsAndAttributesAccounted : Bool
  taxPaid : Bool
  alternativeAttributeAgreement : Bool
  alternativeDataSupplied : Bool
  ownershipChainInformationComplete : Bool
  intermediariesComplyAsRequired : Bool
  deriving Repr,ToJson,FromJson

def returnMethod (p : SettlementProof) :=
  p.returnsIncludingAttributeYears && !p.isOnlyAARorTrackingReport &&
   p.allItemsAndAttributesAccounted && p.taxPaid
def agreementMethod (p : SettlementProof) :=
  p.alternativeAttributeAgreement && p.alternativeDataSupplied && p.taxPaid
def settlesPortion (p : SettlementProof) :=
  p.ownershipChainInformationComplete && p.intermediariesComplyAsRequired &&
     (returnMethod p || agreementMethod p)

structure PassiveShare where
  partnership469k2 : Bool
  partnerAllYears : Bool
  within469a2AllYears : Bool
  specifiedLossThroughout : Bool
  reviewedLossCents : Nat
  adjustmentYearLossCents : Nat
  demonstratedNetDecreaseCents : Nat
  deriving Repr,ToJson,FromJson

def specifiedLoss (p : PassiveShare) := min p.reviewedLossCents p.adjustmentYearLossCents
def specifiedPartner (p : PassiveShare) :=
   p.partnership469k2 && p.partnerAllYears && p.within469a2AllYears &&
      p.specifiedLossThroughout && specifiedLoss p>0
def passiveShare (p : PassiveShare) :=
   if specifiedPartner p then min (specifiedLoss p) p.demonstratedNetDecreaseCents else 0

inductive LowerRateBasis where
 | none | cCorp | capitalOrQualifiedDividend (highestOnItemBps : Nat)
 deriving Repr,ToJson,FromJson,DecidableEq

-- Amounts in these categories are disjoint. For a reallocation the
-- settlement list has evidence for every affected partner. A deficient
-- partner prevents excluding any part by return/payment modification.
structure ReliefOnSubgroup where
  eligibleSettlementCents : Nat
  affectedPartners : List SettlementProof
  allAffectedReallocationOwnersIncluded : Bool
  demonstratedTaxExemptShareCents : Nat
  passive : PassiveShare
  discretionaryReductionCents : Nat
  lowerRateBasis : LowerRateBasis
  approvedRateBps : Nat
  varyingSharesOverMultipleItems : Bool
  distributiveCents : Nat
  hypotheticalAssetSaleShareCents : Nat
  deriving Repr,ToJson,FromJson

structure AdjustmentLedger where
  items : List LedgerItem
  creditOrDirectTax : Bool
  relief : ReliefOnSubgroup
  deriving Repr,ToJson,FromJson

def positiveBase (g : AdjustmentLedger) := (g.items.map nettablePart).sum.toNat

def returnedShare (g : AdjustmentLedger) : Nat :=
  let r := g.relief
  if !r.affectedPartners.isEmpty && r.affectedPartners.all settlesPortion &&
     (!g.items.any (·.reallocation) || r.allAffectedReallocationOwnersIncluded)
  then r.eligibleSettlementCents else 0

-- Under §§6226(b)(4) and 6227(b)(1) return modification and the
-- ordinary modification submission clock do not apply.
structure ModificationWindow where
  within270DayPeriodOrAgreedExtension : Bool
  approved : Bool
  specialTierOrAAR : Bool
  deriving Repr,ToJson,FromJson

def approvedModification (w : ModificationWindow) :=
    w.approved && (w.specialTierOrAAR || w.within270DayPeriodOrAgreedExtension)

def decrease6225 (w : ModificationWindow) (g : AdjustmentLedger) :=
  if approvedModification w then
    let r := g.relief
    (if w.specialTierOrAAR then 0 else returnedShare g) +
       r.demonstratedTaxExemptShareCents + passiveShare r.passive + r.discretionaryReductionCents
  else 0

def lowerFloor (cRate : Nat) : LowerRateBasis → Option Nat
  | .none => none
  | .cCorp => some cRate
  | .capitalOrQualifiedDividend high => some high

def lowerShare (r : ReliefOnSubgroup) :=
  if r.varyingSharesOverMultipleItems then r.hypotheticalAssetSaleShareCents else r.distributiveCents

structure RateYear where
  highest1 : Nat
  highest11 : Nat
  deriving Repr,ToJson,FromJson
def bba2025 : RateYear := ⟨3700,2100⟩
def highestBBA (y : RateYear) := max y.highest1 y.highest11

-- One unit is 1/10,000 cent. Bound every permitted reduction by
-- the subgroup's positive amount. Net negatives stay in their subgroup.
def imputedLedger (y : RateYear) (m : ModificationWindow) (g : AdjustmentLedger) :=
  let net := positiveBase g - decrease6225 m g
  let high := highestBBA y
  let r := g.relief
  let floor := lowerFloor y.highest11 r.lowerRateBasis
  if g.creditOrDirectTax then net*10000
  else if approvedModification m && floor.any (fun b => b≤r.approvedRateBps && r.approvedRateBps<high) then
     let lower := min net (lowerShare r)
     (net-lower)*high + lower*r.approvedRateBps
  else net*high

def imputed (y : RateYear) (m : ModificationWindow) (gs : List AdjustmentLedger) :=
   (gs.map (imputedLedger y m)).sum

theorem negative_reallocation (x : LedgerItem) (negative : x.deltaCents<0) (move : x.reallocation) :
   nettablePart x=0 := by simp [nettablePart,negative,move]

theorem no_unapproved_relief (y : RateYear) (m : ModificationWindow) (g : AdjustmentLedger)
    (h : ¬approvedModification m) :
   imputedLedger y m g=positiveBase g*(if g.creditOrDirectTax then 10000 else highestBBA y) := by
   simp [imputedLedger,decrease6225,h]
   split <;> rfl

def baseRelief : ReliefOnSubgroup :=
  ⟨0,[],false,0,⟨false,false,false,false,0,0,0⟩,0,.none,0,false,0,0⟩
def allowedChange : ModificationWindow := ⟨true,true,false⟩
def ordinaryLedger (amount : Int) : AdjustmentLedger :=
   ⟨[⟨amount,false,false,false⟩],false,baseRelief⟩
def earningsMoved : AdjustmentLedger :=
   ⟨[⟨1000000,true,false,false⟩,⟨-1000000,true,false,false⟩],false,
    {baseRelief with lowerRateBasis:= .cCorp, approvedRateBps:=2100, distributiveCents:=1000000}⟩
def creditRestored := {ordinaryLedger 20000 with creditOrDirectTax:=true}

theorem same_total_two_partners :
  imputed bba2025 ⟨true,false,false⟩ [earningsMoved,creditRestored]=390000*10000 ∧
  imputed bba2025 allowedChange [earningsMoved,creditRestored]=230000*10000 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
