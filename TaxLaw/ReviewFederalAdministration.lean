import TaxLaw.ReviewFederalBasics
import TaxLaw.ServiceOrLease

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open DefinitionLaw (Arrangement leased works)

def leaseTerms (a : Arrangement) : Findings :=
  if !a.housing.all DefinitionLaw.validHousing then
    [give (.missing "Total units and valid low-income occupancy count")]
  else match leased {a with ordinary := none} with
  | some .subsectionInapplicable => [give (.barred "Applying §7701(e) to the excepted housing")]
  | some .mandatoryService => [give (.duty "Treat this arrangement as a service contract for chapter 1")]
  | _ =>
    [give (.duty "Weigh all relevant or analogous lease factors for this contract or arrangement"),
     give (.reference "US:7701/e/1"), give (.reference "US:7701/e/2")] ++
    withFact "Possession, control, interest, provider risk, concurrent use and relative price"
      a.ordinary fun w =>
      [test "Recipient has possession" w.recipientHasPhysicalPossession,
       test "Recipient controls the property" w.recipientControls,
       test "Recipient has a significant interest" w.recipientSignificantEconomicOrPossessoryInterest,
       test "Provider lacks material nonperformance risk" w.providerNoSeriousFinancialRiskFromNonperformance,
       test "Provider lacks significant concurrent unrelated use" w.providerNoSignificantConcurrentServiceToUnrelatedPersons,
       test "Price does not substantially exceed rent" w.priceDoesNotSubstantiallyExceedPeriodRent,
       give (.missing "Independent weighing of all relevant factors under §7701(e) for a general lease characterization")]

def serviceRegulations : Rule :=
  rule (fun x : Option Arrangement =>
    [give (.right "Treasury may issue regulations necessary or appropriate to implement §7701(e)")] ++
    withFact "Chapter 1 arrangement, property and recipient rights" x leaseTerms)
    (some (works false))

theorem statutory_service_lost_at_fixed_sale :
    (leaseTerms (works false)).map judge =
      [.enacted (.duty "Treat this arrangement as a service contract for chapter 1")] ∧
    ((leaseTerms (works true)).map judge)[3]? =
      some (.enacted (.missing "Possession, control, interest, provider risk, concurrent use and relative price")) :=
  by decide +kernel

/-- Rev. Proc. 2025-1 §§11.05–.06 for a taxpayer separately relying on
    a revoked or modified IRS letter ruling, subject to specific exceptions. -/
structure RulingReliance where
  recipientOrDirectTaxEffect : Bool
  controllingFactsOmittedOrMisstated : Bool
  transactionFactsMateriallyDifferent : Bool
  controllingFactsChangedDuringSeries : Bool
  lawChanged : Bool
  originallyProposedTransaction : Bool
  goodFaithReliance : Bool
  detrimentIfRetroactive : Bool
  deriving Repr, ToJson, FromJson

def defectiveFacts (q : RulingReliance) :=
  q.controllingFactsOmittedOrMisstated || q.transactionFactsMateriallyDifferent ||
    q.controllingFactsChangedDuringSeries

def usualProtection (q : RulingReliance) :=
  q.recipientOrDirectTaxEffect && !defectiveFacts q && !q.lawChanged &&
    q.originallyProposedTransaction && q.goodFaithReliance && q.detrimentIfRetroactive

inductive RulingKind where
  | courtDecision
  | administrativeDetermination
  | revokedOrModifiedLetter (taxpayer : RulingReliance)
  | regulation
  | unrelated
  deriving Repr, ToJson, FromJson

def retroactivityTerms (r : RulingKind) : Findings :=
  let authority := give (.right "Treasury may prescribe the extent of prospective application of this internal-revenue ruling")
  match r with
  | .unrelated => [whenTrue false (.right "Limit retroactivity under §7805(b)(8)")]
  | .regulation => [give (.reference "US:7805/b/1 through b/7")]
  | .courtDecision | .administrativeDetermination => [authority]
  | .revokedOrModifiedLetter q =>
    [authority,
     whenTrue (q.recipientOrDirectTaxEffect && defectiveFacts q)
       (.duty "Apply retroactively for controlling fact defects under Rev. Proc. 2025-1 §11.05"),
     test "General protection from retroactive revocation or modification under §11.06" (usualProtection q),
     give (.reference "Rev. Proc. 2025-1 §§11.07–11.11 for special transactions and requests for relief")]

def regulatoryDiscretion : Rule :=
  follow "Kind of determination and, for a letter, controlling facts and reliance" retroactivityTerms
    (.revokedOrModifiedLetter ⟨true,false,false,false,false,true,true,true⟩)

theorem adverse_reliance_insufficient (q : RulingReliance) :
    usualProtection {q with controllingFactsOmittedOrMisstated := true, detrimentIfRetroactive := true} = false ∧
    usualProtection {q with originallyProposedTransaction := false, goodFaithReliance := true} = false :=
  by simp [usualProtection,defectiveFacts]

structure AssessmentMaterial where
  item : String
  assessmentOrCollectionOfInternalRevenue : Bool
  prepared : Bool
  distributed : Bool
  deriving Repr, ToJson, FromJson

def materialDuties (x : AssessmentMaterial) : Findings :=
  [whenTrue (x.assessmentOrCollectionOfInternalRevenue && !x.prepared) (.duty ("Prepare " ++ x.item)),
   whenTrue (x.assessmentOrCollectionOfInternalRevenue && !x.distributed) (.duty ("Distribute " ++ x.item))]

def distributionRules : Rule :=
  rule (fun items : Option (List AssessmentMaterial) =>
    [give (.duty "Treasury prepares and distributes instructions, regulations, directions, forms, blanks, stamps and other internal-revenue assessment and collection materials")] ++
    withFact "Materials, subject matter, preparation and distribution records" items (·.flatMap materialDuties))
    (some [⟨"assessment form",true,true,false⟩,⟨"collection instructions",true,true,true⟩])

theorem preparation_leaves_delivery (s : String) :
    (materialDuties ⟨s,true,true,false⟩).map judge =
      [.unmet,.enacted (.duty ("Distribute " ++ s))] := by rfl

end TaxLaw.ReviewFederal
