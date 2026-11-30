import TaxLaw.SingleArticleOutcomes
import TaxLaw.AdverseTitle
import TaxLaw.RedemptionError
import TaxLaw.SaleAgreement
import TaxLaw.Secured

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificTaxSaleTest where
  | byCA_3802 («facts» : TaxLaw.Date)
  | byCA_3950 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_3962 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_3964 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_3966 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_3967 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_3969 («facts» : TaxLaw.DefaultSale.Trial)
  | byCA_4116 («facts» : TaxLaw.OwnerRedemption.ErrorClaim)
  deriving Repr, ToJson, FromJson

inductive SpecificTaxSaleResult where
  | resultCA_3802 (value : SourceReading.Decision (TaxLaw.DefaultSale.Moment))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_3964 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def specificTaxSalePlan : SpecificTaxSaleTest → Plan SpecificTaxSaleResult
  | .byCA_3802 x =>
    ⟨"3802",[singleArticle DefaultSale.effectiveFloor.rule .resultCA_3802
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3950 x =>
    ⟨"3950",[singleArticle DefaultSale.standing.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3962 x =>
    ⟨"3962",[singleArticle DefaultSale.noDefaultAlone.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3964 x =>
    ⟨"3964",[singleArticle DefaultSale.adverse.rule .resultCA_3964
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3966 x =>
    ⟨"3966",[singleArticle DefaultSale.securedRight.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3967 x =>
    ⟨"3967",[singleArticle DefaultSale.quiet.rule .resultCA_3964
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_3969 x =>
    ⟨"3969",[singleArticle DefaultSale.executeOrder.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_4116 x =>
    ⟨"4116",[singleArticle OwnerRedemption.tooLate.rule .resultCA_3964
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificTaxSaleRule := readPlan specificTaxSalePlan
theorem specificTaxSale_cases (k : String) (x : SpecificTaxSaleTest) (v : Judgments SpecificTaxSaleResult) :
    resolve (specificTaxSaleRule k) x = some v ↔ permits (specificTaxSaleRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
