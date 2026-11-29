import TaxLaw.StockEarnings
namespace TaxLaw.ReplacementLaw
open Lean
open DRD (Domestic Portion)
open California (Date)
structure Affiliated where
  togetherAtCloseOfReceiptDay1504aNotB2OrC : Bool
  distributingTaxableYearEnd : Date
  sameGroupEveryDayOfEarningsYear : Bool
  mixedForeignCreditAndDeductionInReceiptYears : Bool
  includes801 : Bool
  effectiveCommonParentElection : Bool
  consentAndRevocation : Bool
  distributing801 : Bool
  earlierEarningsWithoutElectionAndNotAComponentOnlyBecause1563b2D : Bool
  stale1BiiLanguageResolvedForCase : Bool
 deriving ToJson,FromJson,Repr
def elect (s : Affiliated) :=
 s.includes801 && s.effectiveCommonParentElection && !s.consentAndRevocation
def subgroup (s : Affiliated) : Option (Bool × Bool) :=
 if s.distributingTaxableYearEnd.valid && (!s.includes801 || s.stale1BiiLanguageResolvedForCase) then
  let g:=s.togetherAtCloseOfReceiptDay1504aNotB2OrC && s.sameGroupEveryDayOfEarningsYear &&
     s.distributingTaxableYearEnd.stamp>19631231 && !s.mixedForeignCreditAndDeductionInReceiptYears &&
     (!s.includes801 || (elect s && !(s.distributing801 && s.earlierEarningsWithoutElectionAndNotAComponentOnlyBecause1563b2D)))
  some (g,elect s)
 else none
theorem common_parent (s : Affiliated) (v : Bool × Bool) :
 subgroup s=some v ↔ s.distributingTaxableYearEnd.valid ∧ (s.includes801 → s.stale1BiiLanguageResolvedForCase) ∧
 (v.2=true ↔ s.includes801 ∧ s.effectiveCommonParentElection ∧ ¬s.consentAndRevocation) ∧
 (v.1=true ↔ s.togetherAtCloseOfReceiptDay1504aNotB2OrC ∧ s.sameGroupEveryDayOfEarningsYear ∧
   19631231<s.distributingTaxableYearEnd.stamp ∧ ¬s.mixedForeignCreditAndDeductionInReceiptYears ∧
   (s.includes801 → v.2 ∧ (s.distributing801 → ¬s.earlierEarningsWithoutElectionAndNotAComponentOnlyBecause1563b2D))) := by
 rcases v with ⟨a,b⟩;simp [subgroup,elect];grind
inductive PaymentBasis where
 | mutualDeducted591 | qualifiedReit | regulated854 (eligibleAmount : Nat)
 | foreignDomesticEarnings (taxedHere : Nat) | normal
 deriving ToJson,FromJson,Repr
def section243 (q : Nat × PaymentBasis) :=
 match q.2 with
 | .mutualDeducted591 | .qualifiedReit=>some 0
 | .regulated854 a | .foreignDomesticEarnings a=>if a≤q.1 then some a else none
 | .normal=>some q.1
def Received (q : Nat × PaymentBasis) (n : Nat) :=
 match q.2 with
 | .mutualDeducted591 | .qualifiedReit=>n=0
 | .regulated854 a | .foreignDomesticEarnings a=>n=a
 | .normal=>n=q.1
theorem character_first (q : Nat × PaymentBasis) (v : Nat) :
 section243 q=some v ↔ Received q v ∧ v≤q.1:=by
 cases w:q.2 <;>simp [section243,Received,w] <;>grind
def candidate (s : Domestic) := if DRD.screened s then some (DRD.domestic s) else none
def ComesFirst (x : Domestic) (v : Portion) :=
 DRD.screened x ∧ v=DRD.domestic x ∧
 (v.percent=100 ↔ x.investmentCompanyRecipientSBIC ∨ x.qualifyingAffiliated243b) ∧
 (v.percent≠100 → (v.percent=65 ↔ min x.voteAndValue.voteBP x.voteAndValue.valueBP≥2000)) ∧
 (v.percent≠100 → v.percent=65 ∨ v.percent=50) ∧ v.available+v.debtReduction=v.beforeFinancing
theorem domestic_percentage (p : Domestic) (v : Portion) :
 candidate p=some v ↔ ComesFirst p v := by
 have n: (DRD.domestic p).debtReduction≤(DRD.domestic p).beforeFinancing := by
   unfold DRD.domestic;dsimp only
   split
   · omega
   · exact (DRD.interest_maximum ..).2
 have rate:(DRD.domestic p).percent=
    if p.investmentCompanyRecipientSBIC || p.qualifyingAffiliated243b then 100 else DRD.basicRate p.voteAndValue:=rfl
 have a:(DRD.domestic p).available=(DRD.domestic p).beforeFinancing-(DRD.domestic p).debtReduction:=rfl
 simp [ComesFirst,candidate,DRD.basicRate,DRD.held] at *
 grind
def affiliated : Affiliated :=
 ⟨true,⟨2024,12,31⟩,true,false,true,true,false,true,false,true⟩
end TaxLaw.ReplacementLaw
