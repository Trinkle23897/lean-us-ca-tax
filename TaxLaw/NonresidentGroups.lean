import TaxLaw.ElectingGroupMembers
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (GroupKind GroupTax)
inductive GroupInquiry where
 | partnerGroup (member : GroupFacts)
 | directorGroup (member : GroupFacts)
 | serviceGroup (member : GroupFacts)
 | stateIdNumber (year : Nat) (status : ForeignIndividual) (requiredByFTB onlyDueToFinancing6109h : Bool)
 deriving Repr, ToJson, FromJson

inductive GroupJudgment where
 | statement (law : String)
 | computation (allGroups : GroupTax)
 | numberRequired (ssnOrITIN : Bool)
 deriving Repr, DecidableEq, ToJson

def groupStatement (active excuse : Bool) (law : String) :=
  clause active excuse (GroupJudgment.statement law)

def enrolledInGroup (m : GroupFacts) (k : GroupKind) :=
  let value := groupTax2025 m k
  [clause value.isSome False (.computation (value.getD ⟨[],0,0,0⟩) : GroupJudgment),
   groupStatement (forGroup m k && value.isNone) false "Supply complete qualifying 2025 group amounts for a numerical answer.",
   groupStatement (m.filedAlready && forGroup m k) false "Election irrevocable this year. Do not add or remove group members by amendment.",
   groupStatement (m.filedAlready && m.otherPositiveCaliforniaIncomeOffGroup) false
       "Member must file separately and report all California income."]

def adjustsGroup (m : GroupFacts) (k : GroupKind) :=
   groupStatement (forGroup m k && m.filedAlready) false "FTB may adjust member income to reflect Part 10."

def paysGroup (m : GroupFacts) (k : GroupKind) :=
   groupStatement (forGroup m k) false
     "The filing agent must pay the member's tax, additions, interest and penalties as required."

def alienNumber (year : Nat) (s : ForeignIndividual) : List (Norm GroupJudgment) :=
  let applies := year≥2021 && nonresidentAlien s
  [groupStatement applies s.eligibleAndIssuedSSNorITIN "Filing must be allowed without an SSN or ITIN.",
   groupStatement (applies && s.obtainedItSubsequently && s.eligibleAndIssuedSSNorITIN) false
       "FTB may require later documentation of the number."]

def groupStatutes : GroupInquiry → Plan GroupJudgment
 | .partnerGroup m =>
   let k := GroupKind.partnershipSOrLLC
   let can := forGroup m k
   ⟨"18535", [
     [groupStatement can false
        "FTB may provide for group filing instead of §18501. Use the top rate and any additional 1%. Only share computation deductions and directly attributable credits, subject to (b).",
      paysGroup m k] ++ enrolledInGroup m k,
     [groupStatement can (!m.certifiedNoOtherEarnedIncome) "Also deduct qualifying Chapter 5 amounts attributable to earned income from this entity."],
     [groupStatement (can && m.role == .sCorporationShareholder) false "Substitute S corporation and its shareholder."],
     [groupStatement (can && limitedLiabilityInterest m.role) false "Include LLC, registered LLP or foreign LLP classified as a partnership and their interest holders."],
     [adjustsGroup m k]]⟩
 | .directorGroup m =>
   let k := GroupKind.director
   ⟨"18536", [
     [groupStatement (forGroup m k) false
        "FTB may provide for corporation group filing instead of §18501. Apply top rate and any additional 1% to California director compensation without deductions or credits.",
      paysGroup m k] ++ enrolledInGroup m k,
     [adjustsGroup m k]]⟩
 | .serviceGroup m =>
   let k := GroupKind.alienService
   let can := forGroup m k
   ⟨"18537", [
     [groupStatement can false "FTB must provide for taxpayer or authorized entity group filing for §17041(i)(1) services since 2021."],
     [groupStatement can false "Apply top rate and any additional 1%. No deductions. Credits only under §19002."] ++ enrolledInGroup m k,
     [paysGroup m k],alienNumber m.year m.foreignStatus,[adjustsGroup m k],
     [groupStatement true false "FTB may adopt necessary or appropriate regulations."],
     [groupStatement true false "FTB rules, procedures and guidance here are outside Government Code §§11340 et seq."],
     [groupStatement true false "Printed reference is to §18624(f). Check the operative definition.",
      groupStatement (nonresidentAlien m.foreignStatus) (!m.uses18624d2AndPublication1067For18537g)
         "Meets the individual test in §18624(d)(2) and 2025 FTB Publication 1067."]]⟩
 | .stateIdNumber y s prescribed seller =>
   ⟨"18624", [
     [groupStatement true seller "Apply §6109 except as otherwise provided."],
     [clause True False (.numberRequired (identification y s prescribed seller)),
      groupStatement prescribed seller "Supply prescribed identifiers in FTB form and manner subject to (d)."],
     [groupStatement seller false "Disapply seller-financing provisions of §6109(h)."],
     alienNumber y s,
     [groupStatement (nonresidentAlien s) false "Nonresident under §17015 and alien under IRC §7701(b)(1)(B)."]]⟩

theorem excluded_has_no_computation (m : GroupFacts) (k : GroupKind)
    (h : ¬forGroup m k) :
    (enrolledInGroup m k).head?.map judge = some .unmet := by
  simp [enrolledInGroup,groupTax2025,h,judge,clause]

abbrev GroupInquiryOutcome := Judgments GroupJudgment
abbrev groupReviewRule := readPlan groupStatutes

theorem groupReview_cases (k : String) (x : GroupInquiry) (v : GroupInquiryOutcome) :
    resolve (groupReviewRule k) x=some v ↔ permits (groupReviewRule k) x v :=
  prescribed_effect (groupReviewRule k) x v
end TaxLaw.CodeConstructionLaw
