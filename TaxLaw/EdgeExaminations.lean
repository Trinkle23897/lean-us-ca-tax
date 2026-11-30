import TaxLaw.PartialForeignItems
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Parties DetailAudit mayCombine presumed)

/-- IDs designate complete versions of Title 26 including amendments. -/
structure EdgeVersion where
    referenceInArticle : Bool
    otherwiseAppliesTo10_2or11 : Bool
    specifiedInArticle : Option String
    federalForTaxablePeriod : String
    deriving Repr,ToJson,FromJson

def periodLaw (x : EdgeVersion) : Option String :=
    if x.referenceInArticle && !x.otherwiseAppliesTo10_2or11 then
      some (x.specifiedInArticle.getD x.federalForTaxablePeriod)
    else none

theorem article_specific_version (x : EdgeVersion) (v : Option String) :
   some (periodLaw x)=some v ↔
      ((¬x.referenceInArticle ∨ x.otherwiseAppliesTo10_2or11) ∧ v=none) ∨
      (x.referenceInArticle ∧ ¬x.otherwiseAppliesTo10_2or11 ∧
       ((x.specifiedInArticle=none ∧ v=some x.federalForTaxablePeriod) ∨
        (∃ s,x.specifiedInArticle=some s ∧ v=some s))) := by
    cases h : x.specifiedInArticle <;> simp [periodLaw,h] <;> grind

inductive FederalAudit where
    | absent | detailAdjustment | detailNoMadeOrProposed | other
    deriving Repr,DecidableEq,ToJson,FromJson

/-- Relevant federal audits include IRS Appeals and Competent Authority.
    'year' is the year of first FTB contact about the return, not its tax year.
    Stats. 2007 ch. 306 (SB 788), effective January 1, 2008. -/
structure BoardAudit where
   year : Nat
   subject : Bool
   related : Parties
   transferOrLicense936 : Bool
   determination482orN : FederalAudit
   affects25110 : Bool
   demonstratedError : Bool
   demonstratedMinimalChange : Bool
   sameResultUnderOtherSections : Bool
   deriving Repr,ToJson,FromJson

def determination (x : BoardAudit) : DetailAudit :=
   let q := x.determination482orN
   ⟨x.subject,x.related,x.transferOrLicense936,q != .absent,
    q==.detailAdjustment || q==.detailNoMadeOrProposed,x.affects25110,
    x.demonstratedError,x.demonstratedMinimalChange,x.sameResultUnderOtherSections⟩

structure AuthorityAndProof where
   mustExamine : Bool
   allocationPower : Bool
   commensurateIncome : Bool
   generallyUse482WithoutOALReview : Bool
   noInferenceFromAbsence : Bool
   presumeNoFurther : Bool
   presumeNoAdjustment : Bool
   deriving Repr,ToJson,DecidableEq

def examineEdge (x : BoardAudit) : Option AuthorityAndProof :=
   if x.year<2008 then none else
   let allocation := x.subject && mayCombine x.related
   let binds := x.subject && presumed (determination x)
   some ⟨x.subject,allocation,x.subject && x.transferOrLicense936,allocation,
     x.subject && x.determination482orN==.absent,
     binds && x.determination482orN==.detailAdjustment,
     binds && x.determination482orN==.detailNoMadeOrProposed⟩

def unrebutted (p : BoardAudit) : Prop :=
   p.subject ∧ p.affects25110 ∧ ¬p.demonstratedError ∧ ¬p.demonstratedMinimalChange ∧
   ¬p.sameResultUnderOtherSections

theorem rebuttable_irs_effect (x : BoardAudit) (v : AuthorityAndProof) :
   examineEdge x=some v ↔ 2008≤x.year ∧ v.mustExamine=x.subject ∧
    (v.allocationPower ↔ x.subject ∧ 2≤x.related.entities ∧ x.related.commonInterestsControl ∧
       x.related.necessaryToReflectOrPreventEvasion) ∧
    (v.commensurateIncome ↔ x.subject ∧ x.transferOrLicense936) ∧
    v.generallyUse482WithoutOALReview=v.allocationPower ∧
    (v.noInferenceFromAbsence ↔ x.subject ∧ x.determination482orN=.absent) ∧
    (v.presumeNoFurther ↔ unrebutted x ∧ x.determination482orN=.detailAdjustment) ∧
    (v.presumeNoAdjustment ↔ unrebutted x ∧ x.determination482orN=.detailNoMadeOrProposed) := by
   rcases v with ⟨a,b,c,d,e,f,g⟩
   simp [examineEdge]
   rw [Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c),Bool.eq_iff_iff (b:=e),
       Bool.eq_iff_iff (b:=f),Bool.eq_iff_iff (b:=g)]
   cases q : x.determination482orN <;>
     simp [determination,mayCombine,presumed,unrebutted,q,and_assoc] <;> grind

def review482 (fed : FederalAudit) (errorProved : Bool) : BoardAudit :=
    ⟨2025,true,⟨2,true,false,false,true,false⟩,true,fed,true,errorProved,false,false⟩
end TaxLaw.CompanyGroupLaw
