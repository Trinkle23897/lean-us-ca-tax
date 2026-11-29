import TaxLaw.IssuerRules
namespace TaxLaw.EnterpriseLaw
open Lean
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence ⟨c,some true,q⟩ = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
open Franchise (Industry)
def annualCodes : Industry → List Code
    | .operating => [.franchise,.operating]
    | .bank => [.bank]
    | .financing => [.lender,.lenderPeriod]
def bothSchedules (f : Firm) (r : CompanyResult) :=
    let k := classify f.kind
    let a := orderForFirm f r
    (∀ code ∈ annualCodes k, Gives code (.annual (regularQuestion f r)) (.annual (some a))) ∧
      (if k = .operating then Gives .franchise (.ordinaryRate calendar25) (.ordinaryRate a.companyRate)
       else Gives .bankRate (.premiumRate calendar25) (.premiumRate a.companyRate))
theorem selected_schedules (f : Firm) (r : CompanyResult) (ok : JointFirm f r)
    (on : r.attributed.doingUnder23101) (s : ¬r.tax.protectedTrade) : bothSchedules f r := by
   obtain ⟨_,_,_,link,_⟩ := registration_and_industry _ _ ok.2.1
   have a := from_net_charge f r ok on s false
   have b := from_net_charge f r ok on s true
   have key : f.company.state.bankOrFinancial = (classify f.kind != .operating) := by grind
   cases c : classify f.kind <;> rw [c] at a b key <;>
     simp [bothSchedules,c,annualCodes,entered,findRule,ByText.fromRule,
           a,b,key,measuring_2025.1,measuring_2025.2,orderForFirm,regularBps]
def bothSources (r : CompanyResult) :=
    let p := sourceQuestion r
    let w := sourceForFirm r
    Gives .source (.income p) (.income (some w)) ∧
    Gives .subtract (.offset ⟨w.chapter3BeforeOffset,p.ch2TaxOnSamePeriod,true⟩)
              (.offset w.chapter3AfterOffset) ∧
    w.chapter3AfterOffset + p.ch2TaxOnSamePeriod = r.tax.california.regular.toNat
theorem only_if_not_measured (f : Firm) (r : CompanyResult) (ok : JointFirm f r)
    (off : ¬r.attributed.doingUnder23101) : bothSources r := by
   obtain ⟨a,b⟩ := from_income_only _ _ ok off
   have p := (taxable_state_sources _ _).1 a
   have c : offsetChapter2 ⟨(sourceForFirm r).chapter3BeforeOffset,
       (sourceQuestion r).ch2TaxOnSamePeriod,true⟩ = (sourceForFirm r).chapter3AfterOffset := by
       simp [ChapterThree] at p
       simp [offsetChapter2];grind
   simp [bothSources,entered,findRule,ByText.fromRule,c,b,a]
def jointCodes := [Code.federal,.connections,.inactive,.franchise,.operating,.minimumTax,
                   .bank,.lender,.lenderPeriod,.bankRate,.source,.subtract]
def BothActs (f : Firm) (r : CompanyResult) :=
    let v := r.tax.federal
    CorrectAmounts f r ∧
    Gives .connections (.nexus (factsOf f)) (.nexus r.attributed) ∧
    Gives .inactive (.first f.registration) (.first f.company.state.activities.firstTaxableYearAfterSOS) ∧
    Gives .lender (.industry f.kind) (.industry (classify f.kind)) ∧
    Gives .minimumTax (.minimum (minimumQuestion f r)) (.minimum r.tax.california.minimum.toNat) ∧
    Gives .federal (.regular ⟨f.company.us.liability,v.loss.taxable⟩)
       (.regular (.imposed (21*v.loss.taxable) v.regular)) ∧
    (¬r.tax.protectedTrade → if r.attributed.doingUnder23101 then bothSchedules f r else bothSources r)
theorem both_corporate_taxes (f : Firm) (r : CompanyResult) (ran : corporation f = .ok r) :
   BothActs f r := by
   have joint := (company_iff _ _).1 ran
   have proper := tax_from_both_books _ _ joint
   obtain ⟨_,_,first,_⟩ := registration_and_industry _ _ joint.2.1
   refine ⟨proper,?_,?_,?_,?_,?_,?_⟩
   · simp [entered,findRule,ByText.fromRule,(economic_contact _ _).mpr joint.1]
   · simp [entered,findRule,ByText.fromRule,(year_after_formation _ _).mpr first]
   · simp [entered,findRule,ByText.fromRule]
   · simp [entered,findRule,ByText.fromRule,proper.2.1]
   · simp [entered,findRule,ByText.fromRule,proper.2.2.2.2.2.2.2.1]
   · intro s
     split
     · exact selected_schedules _ _ joint ‹_› s
     · exact only_if_not_measured _ _ joint ‹_›
end TaxLaw.EnterpriseLaw
