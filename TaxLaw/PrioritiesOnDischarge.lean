import TaxLaw.DeferredProceeds
import TaxLaw.TuitionDischarge
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw Cancellation

structure DischargeBasis108 where
  debt : Cancellation.Facts
  personallyLiable : Bool
  assetSubjectToIt : Bool
  estateOrCompany : AccountLevel
  afterYearTaxInStatutoryOrder : Bool
  attributes : Attributes
  openingDepreciableBasis : Nat
  electBasis : Choice108
  electReal : Choice108
  businessTerms : BusinessLoan
  tuition : TuitionFacts
  deriving Repr, ToJson, FromJson

def debtByClass (x : DischargeBasis108) :=
  let kind : Debt := match x.debt.purpose with
    | .student _ => .student (recordLoan {x.tuition with year:=x.debt.year})
    | .qualifiedBusinessNotFarm _ =>
       .qualifiedBusinessNotFarm (ExclusionLaw.businessTerms {x.businessTerms with federalElection:=chosen108 x.electReal})
    | other => other
  {x.debt with personalObligationOrSubjectProperty:=x.personallyLiable || x.assetSubjectToIt, purpose:=kind}

def currentDischarge (x : DischargeBasis108) :=
  let b := debtByClass x
  let amounts := match b.purpose with
    | .residence m => b.cancellation ≤ m.principalBefore && m.acquisitionSecuredBefore ≤ m.principalBefore
    | .qualifiedBusinessNotFarm _ => b.cancellation ≤ x.businessTerms.principalImmediatelyBefore &&
         !x.businessTerms.qualifiedFarmIndebtedness
    | .farming f => f.lastThreeFarm ≤ f.lastThreeGross
    | _ => true
  if (b.year==2025 || b.year==2026) && amounts && b.personalObligationOrSubjectProperty &&
    b.cancellation≤b.liabilitiesImmediatelyBefore && b.deductibleIfPaid≤b.cancellation
  then some (determine false b) else none

def mortgageIn108 (x : DischargeBasis108) : Option Mortgage :=
  match x.debt.purpose with | .residence m => some m | _ => none

def taxableOrReduced (x : DischargeBasis108) : List EstimateLine :=
  let b := debtByClass x
  let valid := (currentDischarge x).isSome
  let v := determine false b
  let pay := baseLine valid
  let court := Cancellation.court b
  let m := mortgageIn108 x
  let home := fun k => baseLine (valid && m.isSome && k) v.qualifiedHome
  let n := v.reducing
  let elect := x.attributes.depreciableBasisElection
  let after := valid && x.afterYearTaxInStatutoryOrder && elect≤x.openingDepreciableBasis &&
    (elect==0 || chosen108 x.electBasis)
  let led := losses false ⟨n,after,x.attributes⟩
  let used := reduce false n x.attributes
  let ok := led.isSome
  let amount := fun (k : Cancellation.Kind) =>
    fractionLine ok ((used.reductions.filter (fun y => y.opening.category==k)).map (·.consumed)).sum (denominator false k)
  let basis := amount .electBasis
  [pay (n+v.qualifiedHome+v.businessReal) ++ missingEstimate (!valid) "Review amount, date and debt purpose.",
   pay v.bankruptcy,pay v.insolvent,pay v.farm,pay v.businessReal,
   home true,home (b.year<2026),home (m.any (·.sufficientWrittenArrangementBefore2026)),
   taxLine (valid && court) "Title 11 controls.",taxLine (v.insolvent>0) "Apply insolvency before farm or business property.",
   home (m.any (fun k => !k.electInsolvencyInstead)),pay (insolvency b),
   pay n,baseLine ok (consumed used) ++ missingEstimate (valid && n>0 && !ok) "Post-tax attributes and balance limits required.",
   amount .nol,amount .business,amount .minimum,amount .capital,amount .basis,taxLine ok "§1017 basis limits.",
   amount .passiveLoss ++ amount .passiveCredit,amount .foreign,rateAtRow ok 1 1,rateAtRow ok 1 3,metTest after,
   taxLine ok "Current loss first, then originating year order.",taxLine ok "Reduce credits in order of use.",
   basis,baseLine ok x.openingDepreciableBasis,baseLine ok (n-elect)]

def businessAsset108 (x : DischargeBasis108) : List EstimateLine :=
  let b := debtByClass x
  let r := x.businessTerms
  let active := match b.purpose with | .qualifiedBusinessNotFarm .. => true | _ => false
  let ok := (currentDischarge x).isSome && active && !b.cCorporation
  let amount := baseLine ok
  let reduction := (determine false b).businessReal
  let diff := r.marketValueImmediatelyBefore-r.otherQualifiedPrincipalSecuredOnIt
  let choose := chosen108 x.electReal
  let (part,suspend,estate,individual) := match level x.estateOrCompany with
    | .partnerABCG => (true,none,false,false)
    | .corporateABCGexcludeFrom1366andIgnore1367b2 i => (false,some i,false,false)
    | .estateForB1andB5 => (false,none,true,false)
    | .individualForTransferred1017 => (false,none,false,true)
    | .taxpayer => (false,none,false,false)
  let elected := fun k => metTest (chosen108 k)
  [amount reduction,taxLine (ok && reduction>0) "Reduce depreciable real basis under §1017.",
   amount (financed r-diff),amount (financed r),amount diff,amount r.eligibleDepreciableRealBasisAfterOthersExcludingContemplation,
   amount reduction,metTest (ok && r.usedInBusinessSecuredAndIncurredOrAssumedInConnection),
   amount (financed r),metTest (ok && choose),
   taxLine (active && r.qualifiedFarmIndebtedness) "Exclude farm debt from this route.",
   metTest (ok && [PropertyDebt.acquired,.constructed,.reconstructed,.substantiallyImproved].contains r.kind),
   taxLine active "Apply regulations against circumvention.",
   metTest b.personalObligationOrSubjectProperty,metTest x.personallyLiable,metTest x.assetSubjectToIt,
   metTest (court b),baseLine true (insolvency b),taxLine false "Repealed.",
   baseLine true x.openingDepreciableBasis,taxLine part "Apply at partner level.",
   taxLine suspend.isSome "Apply at company level, omit excluded item under §1366.",knownDollars suspend,
   taxLine suspend.isSome "Disregard §1367(b)(2).",
   taxLine estate "Estate reduces attributes." ++ taxLine individual "Individual applies §1017 to transferred property.",
   elected x.electBasis ++ elected x.electReal,
   metTest (x.electBasis.newElectionMadeInRegulatoryManner || x.electReal.newElectionMadeInRegulatoryManner),
   taxLine ((x.electBasis.requestToRevoke && !x.electBasis.secretaryConsents) ||
     (x.electReal.requestToRevoke && !x.electReal.secretaryConsents)) "Consent required.",
   taxLine (estate || individual) "Check exempt property under §1017(c)(1)."]

def yearForgiven (y : Nat) : DischargeBasis108 :=
  let e := Choice108.mk false false false false false
  let t := privateRelief y
  ⟨⟨y,true,false,false,30000,25000,16000,0,false,false,.student (recordLoan t)⟩,
    true,false,.other,true,{nol:=[1200],business:=[700]},0,e,e,professionalDebt,t⟩

theorem private_loan_after_rescue :
    (currentDischarge (yearForgiven 2025)).map (·.taxable)=some 0 ∧
    (currentDischarge (yearForgiven 2026)).map (·.taxable)=some 11000 ∧
    (currentDischarge {yearForgiven 2026 with tuition:={privateRelief 2026 with qualifyingSSNProvided:=true}}).map (·.taxable)=some 0 := by decide

end TaxLaw.IncomeDeductionsLaw
