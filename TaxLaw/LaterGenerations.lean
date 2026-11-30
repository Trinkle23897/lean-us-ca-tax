import TaxLaw.GenerationExemptions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace GSTInstances

deriving instance Repr, ToJson, FromJson for GST.Multiple, GST.Basis, GST.Trustee, GST.Special

end GSTInstances

def successiveGSTRows (x : GST.Multiple) : TradeRows :=
  let next := GST.transferorAfter x.levelOfEachHolder
  let on := x.gstAndHeldInTrustImmediately
  let pour := on && x.transferToAnotherTrust
  let nd := GST.pourAmount x.originalApplicable x.distributionAmount
  [[traceIf on "Successive transfer"],[traceIf on "Initial GST"],[traceIf on "Immediately held in trust"],
   [valueIf (on && next.isSome) (next.getD 0),checkIf (on && next.isNone) "Identify the highest holder"],
   [ratioIf (on && !pour && !x.taxBorneByTrust) (GST.inclusion x.originalApplicable) 1000,
    checkIf (on && x.taxBorneByTrust) "Regulatory adjustment for tax borne by trust"],
   [ratioIf pour nd.1 nd.2],[ratioIf pour nd.1 nd.2]]

def specialGSTRows (x : GST.Special) : TradeRows :=
  let b := match x with | .transferred y => some y | _ => none
  let basis := (b.map GST.basisThousandths).getD 0
  let death := b.any (·.simultaneousDeathTermination)
  let s := match x with | .shares e d i => some (e,d,i) | _ => none
  let estate := s.any (·.1)
  let dis := match x with | .disclaimer => true | _ => false
  let t := match x with | .trustee v => some v | _ => none
  [[ratioIf (b.isSome && !death) basis 1000],[ratioIf death basis 1000],
   [traceIf s.isSome "Separate trust test"],
   [traceIf (!estate && s.any (·.2.1)) "Separate transferor trusts"],
   [traceIf (!estate && s.any (·.2.2)) "Separate independent shares"],
   [traceIf estate "Part of estate during §645 period",
    traceIf (s==some (false,false,false)) "No general authority to divide"],
   [traceIf dis "Apply §2518"],[traceIf (t.any GST.protectedTrustee) "No personal liability for this increase"],
   [traceIf (t.any (·.additionalFromFailed2642cLifetimeNoReturn)) "Failed exclusion and no return"],
   [traceIf (t.any (·.additionalFromRatioExceedingReturnWithAllocation)) "Higher inclusion ratio"],
   [traceIf (t.any (·.knowledgeSufficientOfReturnDutyOrRatioError)) "Knowledge defeats protection"]]

structure SpecialGSTTrust where
  recapture2032A : Bool
  transferorNonresidentNoncitizen : Bool
  initial : GST.Parcel
  initialNotSubjectTo11Or12 : Nat
  allocated : Nat
  arrangementInsteadOfTrust : Bool
  deriving Repr, ToJson, FromJson

def initialGSTTrust (q : SpecialGSTTrust) : Option GST.Fraction := do
  let n := q.initialNotSubjectTo11Or12
  let d := GST.denominator q.initial
  guard ((n==0 || q.transferorNonresidentNoncitizen) && n≤q.initial.valueAtRequiredDate &&
    q.allocated≤Wealth.exclusion)
  return ⟨q.allocated+n,d⟩

def regulatedGSTRows (q : SpecialGSTTrust) : TradeRows :=
  let a := initialGSTTrust q
  [[traceIf true "Secretary prescribes necessary regulations"],
   [checkIf q.recapture2032A "Coordinate additional estate tax under §2032A"],
   [ratioIf (q.transferorNonresidentNoncitizen && a.isSome) ((a.map GST.inclusion).getD 0) 1000,
    checkIf a.isNone "Check initial non-tax portion and exemption allocation"],
   [traceIf q.arrangementInsteadOfTrust "Adjust treatment of equivalent arrangement"]]

structure ExemptTrustTax where
  grant : LifetimeTransfer
  parcel : GST.Parcel
  atAddition : Option (Nat × GST.Fraction)
  subsequentEvent : SkipTaxCase
  deriving Repr, ToJson, FromJson

structure ExemptTrustAssessment where
  given : Nat
  leftAfterDirectAndIndirect : Nat
  applicable : GST.Fraction
  subsequentTransfer : SkipReport
  deriving Repr, DecidableEq, ToJson

def additionToTrust (x : ExemptTrustTax) : Option ExemptTrustAssessment := do
  let v := x.grant.calculation
  let d := GST.denominator x.parcel
  let (timing,given) ← lifetimeAmount x.grant
  guard (!v.isDirectSkip && v.toTrust.isSome && timing.2==x.parcel.valueAtRequiredDate &&
    v.neededForZero==d && timing.1≤x.subsequentEvent.transferred.stamp)
  let fraction := match x.atAddition with
    | none => GST.Fraction.mk given d
    | some (value,f) => GST.recompute given d value f
  let .trust t b tax := x.subsequentEvent.origin | none
  let transfer := {t with applicableFraction := fraction}
  let result ← skipResult {x.subsequentEvent with origin := .trust transfer b tax}
  return ⟨given,GST.initial v - given,fraction,result⟩

def linkedAllocationRule (k : String) (q : ExemptTrustTax) : Option (Resolution ExemptTrustAssessment) := do
  guard (["US:2631","US:2632","US:2642"].contains k)
  let r ← additionToTrust q
  return .onlyWhen true r r

theorem linkedAllocation_exact (k : String) (q : ExemptTrustTax) (r : ExemptTrustAssessment) :
    resolve (linkedAllocationRule k) q = some r ↔ permits (linkedAllocationRule k) q r :=
  prescribed_effect _ _ _

def indirectExample (early : Nat) : LifetimeTransfer :=
  let t := GST.Trust.mk true 100000 early 0 0 false false false
  let v := GST.Lifetime.mk false true (some t) .none true true false
    ((California.Date.mk 2025 1 1).stamp,100000) none 60000 35000 100000
  ⟨v,0,0,true⟩

def transferLater : ExemptTrustTax :=
  ⟨indirectExample 25000,⟨100000,0,0⟩,some (100000,⟨1,4⟩),trustTax true⟩

def mixedNRATrust : SpecialGSTTrust := ⟨false,true,⟨1000,0,0⟩,800,50,false⟩

theorem same_year_direct_priority :
    (lifetimeAmount (indirectExample 25000)).map (·.2) = some 25000 ∧
    electGST ⟨true,true,13990000,500000,1,false⟩ = none := by decide +kernel

theorem quarter_corpus_exactly :
    (lifetimeAmount (indirectExample 25001)).map (·.2) = some 0 ∧
    GST.indirect (indirectExample 25000).calculation = true := by decide +kernel

theorem death_termination_basis_loss :
    GST.basisThousandths ⟨100000,80000,0,true,80000,⟨1,4⟩⟩ = 85000000 := by decide +kernel

theorem prorate_default_after_death :
    let p := GST.atDeath 900 [⟨500,1000⟩,⟨1000,1000⟩] [⟨1500,500⟩]
    p.1.numerators = [300000*p.1.denominator,600000*p.1.denominator] ∧
    p.2.milliDollarsUsed = 0 := by decide +kernel

theorem successive_transfer_shift :
    GST.transferorAfter [4,2,3] = some 1 ∧ GST.pourAmount ⟨1,4⟩ 12000 = (12000,4) := by decide +kernel

theorem assigned_exemption_reaches_termination :
    (additionToTrust transferLater).map (·.subsequentTransfer.gstCents) = some 5850000 := by decide +kernel

theorem nra_trust_inclusion :
    (initialGSTTrust mixedNRATrust).map GST.inclusion = some 150 := by decide +kernel

inductive ExemptionQuestions where
  | power (facts : GST.Election2631)
  | priority (facts : SkipAllocation)
  | ratio (facts : InclusionCalculation)
  | successive (facts : GST.Multiple)
  | later (facts : GST.Special)
  | oversight (facts : SpecialGSTTrust)
  deriving Repr, ToJson, FromJson

def skipExemptionPlan : ExemptionQuestions → Plan TradeEffect
  | .power x => ⟨"US:2631",availableGSTRows x⟩
  | .priority x => ⟨"US:2632",allocationGSTRows x⟩
  | .ratio x => ⟨"US:2642",inclusionGSTRows x⟩
  | .successive x => ⟨"US:2653",successiveGSTRows x⟩
  | .later x => ⟨"US:2654",specialGSTRows x⟩
  | .oversight x => ⟨"US:2663",regulatedGSTRows x⟩

abbrev skipExemptionRule := readPlan skipExemptionPlan
theorem skipExemption_cases (k : String) (x : ExemptionQuestions) (v : Judgments TradeEffect) :
    resolve (skipExemptionRule k) x = some v ↔ permits (skipExemptionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
