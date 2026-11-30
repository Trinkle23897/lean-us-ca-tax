import TaxLaw.AccumulatedTaxBase

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Norm Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure PropertyUse where
  operationAndMaintenance162And167 : Nat
  rentAndUseCompensation : Nat
  secretarySatisfiedUnderRegulations : Bool
  highestObtainableRentIncludingNone : Bool
  bonaFideForProfitBusiness : Bool
  reasonableProfitExpectation : Bool
  necessaryToBusiness : Bool
  deriving Repr, FromJson, ToJson
def unrestricted (p : PropertyUse) :=
  p.secretarySatisfiedUnderRegulations && p.highestObtainableRentIncludingNone &&
    p.bonaFideForProfitBusiness && (p.reasonableProfitExpectation || p.necessaryToBusiness)
def disallowedPropertyCost (p : PropertyUse) :=
  if unrestricted p then 0 else p.operationAndMaintenance162And167 - p.rentAndUseCompensation

theorem property_deduction_capped (p : PropertyUse) (h : ¬ unrestricted p) :
    p.operationAndMaintenance162And167 - disallowedPropertyCost p =
      min p.rentAndUseCompensation p.operationAndMaintenance162And167 := by
  simp [disallowedPropertyCost,h] <;> omega

structure UndistributedItems where
  -- Contribution base determined under §170(b)(2) and (d)(1) apart
  -- from the percentage ceiling, before correcting property expenses.
  baseBeforePropertyAdjustment : Int
  allowable170b1ABDEOnRecomputedBase : Nat
  priorYearLossWithoutDisallowedPartVIII : Nat
  gains : CapitalTax
  property : List PropertyUse
  deriving Repr, FromJson, ToJson

def disallowedExpenses (u : UndistributedItems) := (u.property.map disallowedPropertyCost).sum
def contributionBase (u : UndistributedItems) := u.baseBeforePropertyAdjustment + disallowedExpenses u
def adjusted545 (a : BaseAdjustments) (u : UndistributedItems) :=
  basic a u.allowable170b1ABDEOnRecomputedBase + disallowedExpenses u -
    u.priorYearLossWithoutDisallowedPartVIII - netGainDeduction u.gains
def undistributedFifths (a : BaseAdjustments) (u : UndistributedItems) (d : DividendPeriod) :=
  let net := adjusted545 a u
  (5*net - phcPaidFifths d net).toNat

-- §542(c)(5) excludes foreign corporations in 2025. Preserve the
-- historical calculations in §545(a), (b)(7), and (c) as blocked branches.
structure ForeignPHC where
  maximumUSValueBasisPointsLastHalf958a : Nat
  entirelyNonresidentAlienIndividualOwnershipLastHalf : Bool
  net543a7AfterAttributableExpensesAndAdjustments : Nat
  nontreatyECIGain : Nat
  deriving Repr, FromJson, ToJson

def undistributedRows (a : BaseAdjustments) (u : UndistributedItems) (d : DividendPeriod)
    (foreign : Option ForeignPHC) : Plan Effect :=
  let ext := foreign.isSome
  let valid := dated d && a.organization248 ≤ a.specialDeductionsIncluding248
  let apply := valid && !ext
  let g := u.gains
  let dollars := fun n => [clause apply False (Effect.dollars n)]
  let evidence := fun (f : PropertyUse → Bool) =>
    clause (apply ∧ u.property.any f) False (Effect.instruction "Property satisfies this element. Apply all tests per property.")
  let bp := (foreign.map (·.maximumUSValueBasisPointsLastHalf958a)).getD 0
  ⟨"US:545",[
    [clause valid ext (.rationalDollars (undistributedFifths a u d) 5),
     clause (ext ∧ bp ≤ 1000) ext (.rationalDollars (undistributedFifths a u d * bp) 50000),
     clause ext False (.instruction "Foreign corporation excluded by §542(c)(5)."),
     clause (¬valid) False (.review "Verify payment dates, consent totals, remittances and organization deduction.")],
    [clause apply False (.signedDollars (adjusted545 a u))],
    dollars (accrued a),
    [clause apply False (.signedDollars (contributionBase u)),
     clause apply False (.dollars u.allowable170b1ABDEOnRecomputedBase),
     clause apply False (.instruction "Use §170(b)(1)(A), (B), (D), (E). Disregard (b)(2) and (d)(1) limits.")],
    dollars (deniedVIII a),
    [clause apply False (.dollars a.nol172),clause apply False (.dollars u.priorYearLossWithoutDisallowedPartVIII)],
    dollars (netGainDeduction g),
    dollars g.subtitleTaxesExceptThisPart,
    dollars g.taxesRecomputedWithoutGains,
    dollars (disallowedExpenses u),
    [evidence (·.highestObtainableRentIncludingNone)],
    [evidence (·.bonaFideForProfitBusiness)],
    [evidence (fun p => p.reasonableProfitExpectation || p.necessaryToBusiness)],
    [clause ext ext (.dollars ((foreign.map (·.nontreatyECIGain)).getD 0))],
    [clause (foreign.any (·.entirelyNonresidentAlienIndividualOwnershipLastHalf)) ext
      (.dollars ((foreign.map (·.net543a7AfterAttributableExpensesAndAdjustments)).getD 0))]]⟩

inductive CompanyBases where
  | taxable535 (regular : BaseAdjustments) (adjustments : AccumulatedItems) (deduction561 : Nat)
  | taxable545 (regular : BaseAdjustments) (adjustments : UndistributedItems)
      (period : DividendPeriod) (foreign : Option ForeignPHC)
  deriving Repr, FromJson, ToJson
def companyBasesPlan : CompanyBases → Plan Effect
  | .taxable535 a x paid => accumulatedRows a x paid
  | .taxable545 a x d foreign => undistributedRows a x d foreign
abbrev companyBasesRule := readPlan companyBasesPlan
theorem companyBases_cases (k : String) (q : CompanyBases) (v : Judgments Effect) :
    resolve (companyBasesRule k) q = some v ↔ permits (companyBasesRule k) q v :=
  prescribed_effect _ _ _

def propertyLateProof : PropertyUse := ⟨21000,13000,false,true,true,false,true⟩
def ordinaryItems : UndistributedItems := ⟨91160,0,0,⟨0,19144,19144⟩,[]⟩
theorem approval_determines_property_deduction :
    disallowedPropertyCost propertyLateProof = 8000 ∧
    disallowedPropertyCost {propertyLateProof with secretarySatisfiedUnderRegulations := true} = 0 ∧
    contributionBase {ordinaryItems with property := [propertyLateProof]} = 99160 ∧
    undistributedFifths adjustedReturn ordinaryItems (electedAfterClose 15) = 5*42016 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
