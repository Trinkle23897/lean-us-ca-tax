import TaxLaw.CorporateSubchapterAndLoss
import TaxLaw.AccountingArticles
namespace TaxLaw.AnnualTaxLaw
open Lean
open AccountingYear
deriving instance Repr,ToJson,FromJson for Accounts.Period
def selectedYear (caCompany : Bool) (s : Accounts.Period) :=
  Accounts.period caCompany s

theorem priority_of_short_period (caCompany : Bool) (s : Accounts.Period) (v : Accounts.Year) :
    some (selectedYear caCompany s)=some v ↔
       (∀ first last, s.shortReturn=some (first,last) → v=.short first last) ∧
       (s.shortReturn=none →
        (caCompany → v=Accounts.ordinary s) ∧
        (¬caCompany → v=s.domesticSalesCompanyYear.getD (s.elected444.getD
           (if s.personalServicesMandate ∧ ¬s.establishedBusinessPurpose then .calendar else Accounts.ordinary s)))) := by
  unfold selectedYear Accounts.period
  cases h : s.shortReturn with
  | some d => obtain ⟨a,b⟩:=d; simp;grind
  | none =>
    cases caCompany <;> cases a : s.domesticSalesCompanyYear <;>
      cases b : s.elected444 <;> simp <;> grind

def changeRule (ca : Bool) (p : ShortFacts) := consented ca p.company p.proposal

theorem authority_for_changed_year (ca : Bool) (x : ShortFacts) (v : Bool) :
    some (changeRule ca x)=some v ↔
      let p := x.proposal
      (v=true ↔ (p.changedPeriod ∨ deemed p) ∧
        (¬ca ∧ p.secretaryApproval ∨ ca ∧ (p.boardApproval ∨
           (¬x.company ∧ p.estate ∧ p.previousChangesWithoutBoardApproval=0)))) := by
  cases ca <;> cases v <;> simp [changeRule,consented,changed,estateFree] <;> grind

def returnRules (ca : Bool) (x : ShortFacts) :=
  (Accounts.needs ca (short ca x), if ca then sameSatisfied x else true)

def ShortTrigger (ca : Bool) (x : ShortFacts) :=
  changeRule ca x ∨ (x.partYearExistence ∧ ¬(x.company ∧ x.terminatesByF)) ∨
  (ca ∧ (x.boardTerminationApplicable ∨ x.federalShortRequired))

theorem triggers_and_matching_year (ca : Bool) (x : ShortFacts) (v : Bool × Bool) :
    some (returnRules ca x)=some v ↔
     (v.1=true ↔ ShortTrigger ca x) ∧
     (v.2=true ↔ ¬ca ∨ ¬x.proposal.differsFromFederal ∨ x.proposal.stateInitiated ∨
        x.proposal.boardApproval ∨ (x.company ∧ v.1) ∨ (¬x.company ∧ x.boardTerminationApplicable)) := by
  have s : Accounts.needs ca (short ca x) ↔ ShortTrigger ca x := by
     cases ca <;> cases h : x.company <;>
       simp [short,Accounts.needs,ShortTrigger,changeRule,h] <;> grind
  rcases v with ⟨a,b⟩
  simp only [←s,returnRules,sameSatisfied,variance,mandatedCA]
  cases ca <;> simp <;> grind

structure ShortPersonal where
  months : Nat
  byApprovedChange : Bool
  alternative443b2 : Bool
  fullPersonalAmount : Nat
  gross : Nat
  otherDeductions : Nat
  deriving Repr,ToJson,FromJson

/-- A separate month-based short return of a noncorporate taxpayer.
    Federal amount is the applicable exemption (zero in 2025).
    California amount is the credit under RTC §17054. -/
def personalShare (ca : Bool) (s : ShortPersonal) :=
  if s.months=0 ∨ 12<s.months then none else some (incomeBasis ca s.gross s.otherDeductions
    (AccountingYear.exemption false (!s.byApprovedChange || s.alternative443b2) s.months 12 s.fullPersonalAmount))

theorem credit_or_deduction (ca : Bool) (s : ShortPersonal) (v : Nat × Nat) :
    personalShare ca s=some v ↔ 1≤s.months ∧ s.months≤12 ∧
      let part := if s.byApprovedChange ∧ ¬s.alternative443b2 then
           DRD.ratio s.months 12 s.fullPersonalAmount else s.fullPersonalAmount
      (ca → v=(s.gross-s.otherDeductions,part)) ∧
      (¬ca → v=(s.gross-s.otherDeductions-part,0)) := by
  cases ca <;> simp [personalShare,incomeBasis,AccountingYear.exemption] <;> grind

def shortAMT (s : Nat × Nat × Nat) := tentative s.1 s.2.1 s.2.2

theorem reverse_month_ratios (s : Nat × Nat × Nat) (v : Nat × Nat) :
    shortAMT s=some v ↔ 1≤s.1 ∧ s.1≤12 ∧
      v.1=DRD.ratio 12 s.1 s.2.1 ∧ v.2=DRD.ratio s.1 12 s.2.2 := by
  rcases v with ⟨a,b⟩
  simp [shortAMT,tentative];grind

def jeopardyReturn : ShortFacts :=
  {stateShort false with company := false, partYearExistence := false, boardTerminationApplicable := true}
def ordinary2025 : Accounts.Period :=
  ⟨true,.fiscal 11,false,some (⟨2025,4,1⟩,⟨2025,11,30⟩),none,false,false,none⟩
def personal2025 (ca : Bool) : ShortPersonal := ⟨8,true,false,if ca then 153 else 0,36000,6000⟩
end TaxLaw.AnnualTaxLaw
