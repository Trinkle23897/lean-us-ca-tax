import TaxLaw.ConstructionRules
import TaxLaw.WhereGainsCount
namespace TaxLaw.ConstructionLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def versions (company : Bool) : List Code :=
 if company then [.habitat,.companyPriority,.companyBudget25,.corp25]
 else [.conservation,.priority,.budget25,.personal25]
def basisCodes (company : Bool) : Code × Code × Code × Code :=
 if company then (.habitat,.companyPriority,.companyBudget25,.corp25)
 else (.conservation,.priority,.budget25,.personal25)
def FourRules (company : Bool) (q : OneCarry) (a r f : Nat) (u : Use) :=
  let ks := basisCodes company
  versions company = [ks.1,ks.2.1,ks.2.2.1,ks.2.2.2] ∧
  Gives ks.1 (.carry q) (.carry a) ∧
  Gives ks.2.1 (.land (capacities a r f)) (.land u.disposition.current) ∧
  Gives ks.2.2.1 (.category (heritItem company)) (.category .chargeable) ∧
  Gives ks.2.2.1 (.groupUse (alone a r f)) (.groupUse u.disposition) ∧
  (q.electWholePoolOnTimely3870 →
    Gives ks.2.2.2 (.register (petition company q a r f)) (.register u.elected))
theorem actual_land_credits (company : Bool) (q : OneCarry) (a r f : Nat) (u : Use)
    (fixed : company=false → f=0) (avail : available25 company q=some a)
    (apply : OneAllocation company q a r f u) : FourRules company q a r f u := by
  have cap : Conform.capped (alone a r f).unit=u.disposition :=
      Option.some.inj ((applies_once a r f).1.symm.trans apply.1)
  have amt := exact_heritage company a r f fixed
  rw [cap] at amt
  have kind := classified company
  cases company <;> refine ⟨rfl, (entered ..).mpr (liftRule .carry avail),
      (entered ..).mpr (liftRule .land amt), (entered ..).mpr (liftRule .category kind),
      (entered ..).mpr (liftRule .groupUse apply.1), fun h =>
       (entered ..).mpr (liftRule .register (apply.2.1 h).1)⟩
def PersonalClaim (x : EarlierGift) (t : WagesCarry) :=
   PersonalWithLand x t ∧ ∃ a, FourRules false x.claim a t.owner.california.source.regular.toNat 0 t.applied
def CompanyClaim (x : Preserver) (t : LandReturn) :=
   CompanyWithLand x t ∧ ∃ a, FourRules true x.claim a t.tax.tax.california.regular.toNat
          t.tax.tax.california.minimum.toNat t.applied
theorem from_gift_to_paycheck (x : EarlierGift) (v : WagesCarry) (h : ownerCarry x=.ok v) :
    PersonalClaim x v := by
  have terms := separate_surtaxes _ _ h
  refine ⟨terms,?_⟩
  obtain ⟨a,avail,_,blocked,_⟩ := terms
  exact ⟨a,actual_land_credits _ _ _ _ _ _ (by simp) avail blocked⟩
theorem from_gift_to_corporation (x : Preserver) (v : LandReturn) (h : companyGift x=.ok v) :
    CompanyClaim x v := by
  have terms := deduction_after_allocating _ _ h
  refine ⟨terms,?_⟩
  obtain ⟨_,a,avail,_,blocked,_⟩ := terms
  exact ⟨a,actual_land_credits _ _ _ _ _ _ (by simp) avail blocked⟩
def conforming (company : Bool) : Code := if company then .relatedC else .specifiedC
set_option maxRecDepth 16000 in
theorem actual_table : Code.specifiedC.words[1]? = some wholeTable := by decide +kernel

theorem in_the_annual_table (c : Bool) (y : Nat) (d : California.Date) :
    Gives (conforming c) (.version y) (.version d) ↔ datesAt y=[d] := by
  rw [entered,←one_cutoff]
  cases c <;> change (California.Construction.specifiedDate y).map Reply.version=some (.version d) ↔ _ <;> simp
theorem incorporated_7806 (c : Bool) (m : Material) :
    Gives (conforming c) (.significance m) (.significance false) ↔
    Gives .placement (.significance m) (.significance false) := by
  rw [entered,entered]; cases c <;>rfl
theorem after_notice (c : Bool) (notice d : California.Date) :
    Gives (conforming c) (.statute (true,3)) (.statute 4) ∧
    (ExchangeGainLaw.Gives (if c then .coPlan else .stateEmployee) (.notice notice) (.notice d) ↔
     notice.valid ∧ d.valid ∧ d=ISO.afterMonths notice (12*periodLimit (true,3))) := by
  constructor
  · cases c <;> exact (entered ..).mpr rfl
  · rw [ExchangeGainLaw.entered]
    cases c
    · change (ExchangeGainLaw.notifyPlan .individualCA notice).map ExchangeGainLaw.Reply.notice = some (.notice d) ↔ _
      simpa [periodLimit,Conform.limitationPeriod] using ExchangeGainLaw.assessment_for_plan .individualCA notice d
    · change (ExchangeGainLaw.notifyPlan .companyCA notice).map ExchangeGainLaw.Reply.notice = some (.notice d) ↔ _
      simpa [periodLimit,Conform.limitationPeriod] using ExchangeGainLaw.assessment_for_plan .companyCA notice d
def Measure (v : ExchangeGainLaw.StockTransfer) (forLimit : Bool) : IncomeMeasure :=
  ⟨forLimit,false,v.owner.california.worldAGI,v.owner.federal.line.agi,none⟩
theorem two_columns (x : ExchangeGainLaw.OwnerSale) (v : ExchangeGainLaw.StockTransfer)
  (h : ExchangeGainLaw.toCooperative x=.ok v) :
   ExchangeGainLaw.CorrectEmployeeSale x v ∧
   Gives .specifiedC (.incomeMeasure (Measure v false)) (.incomeMeasure v.owner.california.worldAGI) ∧
   Gives .specifiedC (.incomeMeasure (Measure v true)) (.incomeMeasure v.owner.federal.line.agi) ∧
   v.owner.california.worldAGI-v.owner.federal.line.agi=(v.us.delayed:Int)-v.ca.delayed :=
 ⟨(ExchangeGainLaw.each_employee_sale ..).mp h,(entered ..).mpr rfl,(entered ..).mpr rfl,
   ((ExchangeGainLaw.shares_reinvested ..).mp h).2.2.2.2.2.1⟩
theorem attributable (x : AllocatedShare) (v : PaidOnShare) (h : filePartner x=.ok v) :
   IndependentAllocation x v ∧
   Gives .propertyIncome (.excepted x.terms) (.excepted (v.excludedUnder23040_1,v.attributedToCA)) := by
   have tax := federal_counts_once _ _ h
   exact ⟨tax,(entered ..).mpr (liftRule .excepted tax.2.2.1)⟩
def ThreeRules (x : Trading) (v : AcrossBooks) :=
  Gives .publicFirm (.firmYear x) (.firmYear v.federal) ∧
  Gives .personalFirm (.firmYear x) (.firmYear v.caPersonal) ∧
  Gives .corporateFirm (.firmYear x) (.firmYear v.caCompany) ∧
  Gives .priorFirm (.firmYear x) (.firmYear v.caCompany) ∧
  v.usAndStateSpecialTaxOnly = v.federal.treatment.partnershipTaxUS+v.caCompany.treatment.partnershipTaxCA
theorem which_partnership_law (x : Trading) (v : AcrossBooks) :
  compareFirm x=.ok v ↔ ThreeRules x v := by
  rw [firm_on_both_returns]
  unfold ComparedFirm ThreeRules
  simp only [←one_book,entered]
  have same (j : Adoption) (w : Under7704) :
    underCode j x=some w ↔ (underCode j x).map Reply.firmYear=some (.firmYear w) := by simp
  exact and_congr (same .federal _) (and_congr (same .californiaPersonal _)
    (and_congr (same .californiaCorporate _) (and_congr (same .codeAt2025 _) Iff.rfl)))
end TaxLaw.ConstructionLaw
