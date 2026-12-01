import TaxLaw.ReviewFederalBasics
import TaxLaw.LifeContractBoundaries

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (PolicyReview insuranceContract nearCorridor)

structure PremiumCollection where
  scheduledAnnualFrequency : Nat
  solelyCollectionCents : Nat
  sharedOrOtherExpenseCents : Nat
  deriving Repr, ToJson, FromJson

def frequentExpense (q : PremiumCollection) :=
  if q.scheduledAnnualFrequency > 1 then q.solelyCollectionCents else 0

def collectionAuthority : Rule :=
  rule (fun q : Option PremiumCollection =>
    [give (.right "Treasury may regulate expenses solely from collecting premiums more often than annually")] ++
    withFact "Payment frequency and separately identified collection expense" q fun p =>
      [give (.units "Cents within §7702A(c)(5) rulemaking authority" (frequentExpense p)),
       whenTrue (frequentExpense p > 0) (.missing "Operative regulation and its treatment of those expenses before adjusting seven-pay premiums")])
    (some ⟨1,200,50⟩)

theorem solely_collection_and_subannual (a b : Nat) :
    frequentExpense ⟨1,a,b⟩ = 0 ∧ frequentExpense ⟨2,a,b⟩ = a := by
  simp [frequentExpense]

def policyMeaning : Rule :=
  rule (fun x : Option PolicyReview =>
    [give (.reference "US:7702A/e/1"),give (.reference "US:7702A/e/2"),
     give (.duty "Apply §7702 definitions except where §7702A supplies its own, including amount paid and contract year")] ++
    withFact "Contract history, issue and cash value or guideline/corridor test values" (x.bind insuranceContract) fun v =>
      [test "§7702 life insurance contract" v.tests.qualifies,
       test "§7702A seven-pay limit exceeded" v.tests.sevenPayExceeded,
       test "Modified endowment contract" v.tests.modifiedEndowment])
    (some nearCorridor)

theorem same_life_status_separate_mec_refund :
    (insuranceContract nearCorridor).map (fun v => (v.tests.qualifies,v.tests.modifiedEndowment)) =
      some (true,false) ∧
    (insuranceContract {nearCorridor with refundDays := 61}).map
      (fun v => (v.tests.qualifies,v.tests.modifiedEndowment)) = some (true,true) := by decide +kernel

/-- Section identifiers use the numbering of the January 1993 NAIC texts.
    The §6B reference is limited to the §7A renewal requirement. -/
def policyStandards : List String :=
  ["Reg 7A","Act 6B (Reg 7A)","Reg 7B","Reg 7C","Reg 7D","Reg 7E","Reg 8","Reg 9 except 9F",
   "Reg 10","Reg 11","Reg 12","Reg 23","Act 6C","Act 6D"]

def issuerStandards : List String :=
  ["Reg 13","Reg 14","Reg 20","Reg 21 except 21C(1) and 21C(6)","Reg 22","Reg 24","Reg 25",
   "Act 6F","Act 6G","Act 6H","Act 6I","Act 6J","Act 7"]

/-- Edges encode necessary implementation provisions from the historical text.
    Each pass extends reachability at least one link unless already closed. -/
def incorporatedStandards (links : List (String × String)) : List String :=
  links.foldl (fun seen _ =>
    let more := links.filter (fun edge => seen.contains edge.1)
    (seen ++ more.map Prod.snd).eraseDups) policyStandards

inductive StateStandard where
  | identical (complied : Bool)
  | stricter (complied : Bool)
  | other
  deriving Repr, ToJson, FromJson

structure FormComparison where
  substantiveLanguageDifference : Bool
  substantiveCaptionDifference : Bool
  substantiveFormatDifference : Bool
  substantiveContentDifference : Bool
  deriving Repr, ToJson, FromJson

def similarForm (x : FormComparison) :=
  !(x.substantiveLanguageDifference || x.substantiveCaptionDifference ||
    x.substantiveFormatDifference || x.substantiveContentDifference)

structure LongCareProvision where
  issued : Date
  modelVintageYYYYMM : Nat
  policyImplementationLinks : List (String × String)
  clauseID : String
  state : StateStandard
  comparisonForFormRequirementsOnly : Option FormComparison
  treasuryDetermination : Option Bool
  deriving Repr, ToJson, FromJson

def stateStandardResult (q : LongCareProvision) : Option Bool :=
  match q.state with
  | .stricter true => some true
  | .identical met => if q.issued.stamp > 19991210 then some met else none
  | _ => if q.issued.stamp > 19991210 then q.comparisonForFormRequirementsOnly.map similarForm else none

def longCareTests (q : LongCareProvision) : Findings :=
  let policy := (incorporatedStandards q.policyImplementationLinks).contains q.clauseID
  let issuer := issuerStandards.contains q.clauseID
  let applies := policy || issuer
  if q.modelVintageYYYYMM != 199301 || !q.issued.valid then
    [give (.missing "January 1993 NAIC model provisions and valid contract issue date")]
  else
    [test "Listed §7702B(g)(2) requirement or a necessary implementing provision" policy,
     test "Listed §4980C(c)(1) requirement subject to statutory modifications" issuer,
     whenTrue (q.clauseID == "Reg 12") (.right "Sign an inflation-protection rejection on the application or a separate form")] ++
    if !applies then [] else
      let apparent := stateStandardResult q
      match q.treasuryDetermination with
      | some met =>
        [test "Treasury determined this requirement is met" met,
         whenTrue (apparent.any (· != met)) (.conflict "Record of Treasury determination and parallel state or form evidence disagree")]
      | none => withFact "Parallel state evidence, form comparison for a documentary requirement, or Treasury determination"
          apparent (fun b => [test "Requirement satisfied on the state or form evidence" b])

def longCareStandard : Rule :=
  rule (fun x : Option LongCareProvision =>
    [give (.duty "Treasury determines compliance for §§7702B and 4980C using the NAIC long-term care models as adopted January 1993")] ++
    withFact "Particular model provision, necessary implementation links and compliance records" x longCareTests)
    (some ⟨⟨2025,1,1⟩,199301,[],"Reg 12",.stricter true,none,none⟩)

theorem stricter_failure_requires_federal_comparison (q : LongCareProvision)
    (h : q.issued.stamp > 19991210) :
    stateStandardResult {q with state := .identical false} = some false ∧
    stateStandardResult {q with state := .stricter false} =
      q.comparisonForFormRequirementsOnly.map similarForm := by
  simp [stateStandardResult,h]

theorem necessary_links_extend_only_listed_roots :
    let reached := incorporatedStandards
      [("X","Y"),("Unrelated","Z"),("Reg 8","X")]
    reached.contains "Y" && !reached.contains "Z" && !reached.contains "Reg 9F" :=
  by decide +kernel

end TaxLaw.ReviewFederal
