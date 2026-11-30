import TaxLaw.StatuteResult
import TaxLaw.LienCalendar
import TaxLaw.MandatedCosts
import TaxLaw.RecordedSecurity
import TaxLaw.Secured
import TaxLaw.SeparateRoll
import TaxLaw.SpecialRates
import TaxLaw.TaxReimbursement

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLevyAuthorityInput where
  | readCA_2151 («inScope» : Bool)
  | readCA_2186 («inScope» : Bool)
  | readCA_2188_11 («inScope» : Bool)
  | readCA_2191_5 («earlierLien» : Bool)
  | readCA_2193 («inScope» : Bool)
  | readCA_2195 («unremoved» : Bool) («power» : Bool) («s» : TaxLaw.Secured.Moment) («t» : TaxLaw.Secured.Moment)
  | readCA_2211 («kind» : TaxLaw.LevyAuthority.LocalKind) («otherPoliticalSubdivision» : Bool)
  | readCA_2232 («publicPurpose» : Bool)
  | readCA_2235 («inScope» : Bool)
  | readCA_2237_5 («year» : Nat) («exception» : Bool) («debt» : List TaxLaw.LevyAuthority.DebtRate)
  | readCA_2271_2 («inScope» : Bool)
  | readCA_2192 («different» : Option TaxLaw.Secured.Moment) («year» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactLevyAuthorityValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_2237_5 (value : SourceReading.Decision (Option Nat))
  | outCA_2192 (value : SourceReading.Decision (TaxLaw.Secured.Moment))
  deriving Repr, ToJson, DecidableEq

def enactLevyAuthorityPlan : EnactLevyAuthorityInput → Plan EnactLevyAuthorityValue
  | .readCA_2151 x =>
    ⟨"2151",[SingleDecisionsLaw.singleArticle LevyAuthority.setRates.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2186 x =>
    ⟨"2186",[SingleDecisionsLaw.singleArticle LevyAuthority.personalJudgment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2188_11 x =>
    ⟨"2188.11",[SingleDecisionsLaw.singleArticle LevyAuthority.individualShares.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2191_5 x =>
    ⟨"2191.5",[SingleDecisionsLaw.singleArticle LevyAuthority.noPreference.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2193 x =>
    ⟨"2193",[SingleDecisionsLaw.singleArticle LevyAuthority.executionEffect.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2195 x1 x2 x3 x4 =>
    ⟨"2195",[SingleDecisionsLaw.singleArticle LevyAuthority.presumption.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_2211 x1 x2 =>
    ⟨"2211",[SingleDecisionsLaw.singleArticle LevyAuthority.agency.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_2232 x =>
    ⟨"2232",[SingleDecisionsLaw.singleArticle LevyAuthority.anyPublic.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2235 x =>
    ⟨"2235",[SingleDecisionsLaw.singleArticle LevyAuthority.controllerProcedure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2237_5 x1 x2 x3 =>
    ⟨"2237.5",[SingleDecisionsLaw.singleArticle LevyAuthority.mayAdd.rule .outCA_2237_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_2271_2 x =>
    ⟨"2271.2",[SingleDecisionsLaw.singleArticle LevyAuthority.controllerAdvice.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2192 x1 x2 =>
    ⟨"2192",[SingleDecisionsLaw.singleArticle LevyAuthority.calendar.rule .outCA_2192
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactLevyAuthorityRule := readPlan enactLevyAuthorityPlan
theorem enactLevyAuthority_cases (k : String) (x : EnactLevyAuthorityInput) (v : Judgments EnactLevyAuthorityValue) :
    resolve (enactLevyAuthorityRule k) x = some v ↔ permits (enactLevyAuthorityRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
