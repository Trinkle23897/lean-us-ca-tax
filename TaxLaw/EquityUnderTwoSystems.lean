import TaxLaw.StockExclusionRules
namespace TaxLaw.StockExclusionLaw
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
def needed : List Code := [.stock,.stateShares,.roll,.noRoll,.held,.stateHeld,.additional]
def TaxableInvestment (w g : Nat) (x : Personal.Output) :=
 Gives .additional (.net (simple8960 w g)) (.net (g,x.federal.line.niit))
theorem counts_income (w g : Nat) (x : Personal.Output)
  (h : investment (simple8960 w g)=(g,x.federal.line.niit)) : TaxableInvestment w g x :=
 (entered ..).mpr (liftRule .net (congrArg some h))

def EveryLot (p : Portfolio) (r : SaleReturn) :=
 SaleDecision p r ∧ InvestmentLaw p r ∧ OldStockAMT p.stocks r.us ∧
 TaxableInvestment p.wages (r.us.special28+r.us.other) r.owner ∧
 Gives .stock (.annual p.stocks) (.annual r.us) ∧ Gives .stateShares (.annual p.stocks) (.annual r.ca) ∧
 ∀ s∈lots p.stocks, Gives .stock (.qualify s) (.qualify true) ∧
   Gives .stock (.percent (interval s)) (.percent (table true (interval s)))

theorem portfolio_checks (p : Portfolio) (r : SaleReturn) :
 sold p=.ok r ↔ EveryLot p r := by
 constructor
 · intro h
   have d:=(sale_effect p r).mp h
   have k:=both_returns p r h
   have a:=(one_annual_limit false p.stocks r.us).mpr d.2.1
   have b:=(one_annual_limit true p.stocks r.ca).mpr d.2.2.1
   refine ⟨d,k,separate_rule_57 _ _ a, counts_income _ _ _ k.2.2.2.1,
     (entered ..).mpr (liftRule .annual a),(entered ..).mpr (liftRule .annual b),?_⟩
   intro s hit
   obtain ⟨t,_,_,_,l⟩:=earlier_periods p r h s hit
   exact ⟨(entered ..).mpr (liftRule .qualify t),(entered ..).mpr (liftRule .percent l)⟩
 · intro h; exact (sale_effect p r).mpr h.1

def ReadBoth (p : Reinvest) (r : Rolled) :=
 JointResult p r ∧ TwoBooks p r ∧
 Gives .stock (.qualify p.original) (.qualify r.originalQSBS) ∧
 Gives .stock (.qualify (issuedStock p.next)) (.qualify r.replacementQSBS) ∧
 Gives .roll (.delay (ticket p r)) (.delay r.comparison.postponed) ∧
 Gives .noRoll (.delay (ticket p r)) (.delay 0) ∧
 Gives .roll (.base (ticket p r)) (.base r.comparison.bases) ∧
 TaxableInvestment p.wages r.comparison.federalGain r.owner
theorem replaced_stock (p : Reinvest) (r : Rolled) :
 reinvest p=.ok r ↔ ReadBoth p r := by
 constructor
 · intro h
   have d:=(reinvested p r).mp h
   have x:=tax_now_and_basis p r h
   exact ⟨d,x,(entered ..).mpr (liftRule .qualify d.2.1),
     (entered ..).mpr (liftRule .qualify d.2.2.1),
     (entered ..).mpr (liftRule .delay x.1),(entered ..).mpr (liftRule .delay x.2.1),
     (entered ..).mpr (liftRule .base x.2.2.1),
     counts_income _ _ _ x.2.2.2.2.2.2.2⟩
 · intro h;exact (reinvested ..).mpr h.1

def DifferentSize (q : QSBS.Stock) :=
 (Gives .stock (.issue q) (.issue true) ∧ Gives .beforeAct (.issue q) (.issue false))
    ↔ issueWindow q ∧ sizeDifference q
theorem changed_issuer (q : QSBS.Stock) : DifferentSize q := by
 unfold DifferentSize; rw [entered,entered]
 change (issued true q).map Reply.issue=some (.issue true) ∧
      (issued false q).map Reply.issue=some (.issue false) ↔ _
 simp only [Option.map_eq_some_iff,Reply.issue.injEq,exists_eq_right]
 rw [ceiling_in_effect,ceiling_in_effect]
 simp only [sizeLimit,QSBS.assetsLimit,sizeDifference,Bool.false_eq_true,ite_true,ite_false]
 grind

def PartnershipService (f : Fees) (r : Shifted) :=
 DualClassification f r ∧
 Gives .held (.classify f.interest) (.classify r.filedAsAPI) ∧
 TaxableInvestment f.wages r.stateGain r.owner ∧
 if r.filedAsAPI then
   let one:=totals f.passedGains 1
   let threeYr:=totals f.passedGains 3
   Gives .held (.amounts f.passedGains) (.amounts (one,threeYr,r.federalShort)) ∧
   Gives .stateHeld (.amounts f.passedGains) (.amounts (one,threeYr,0))
 else r.federalShort=0
theorem retained_gain (f : Fees) (r : Shifted) :
 compensation f=.ok r ↔ PartnershipService f r := by
 constructor
 · intro h
   have d:=(only_character f r).mp h
   have all:f.passedGains.all good:=by
     have g:=d.1
     simp only [supported,Bool.and_eq_true,List.all_eq_true] at g ⊢
     grind
   have charge : investment (simple8960 f.wages (sums f))=(sums f,r.owner.federal.line.niit):=by
     have k:=d.2.2.1
     simp only [proceed,checked,Bool.and_eq_true,beq_iff_eq] at k
     rw [k.1.1.2,investment_only]
   refine ⟨d,?_,?_,?_⟩
   · rw [d.2.2.2.1]
     exact (entered ..).mpr rfl
   · rw [d.2.2.2.1]
     exact counts_income _ _ _ charge
   · rw [d.2.2.2.1]
     simp only [applyAmounts]
     by_cases k:api f.interest=true
     · simp only [k,↓reduceIte]
       have us:worksheet false f.passedGains=some (totals f.passedGains 1,totals f.passedGains 3,converted f):=by
         simp [worksheet,converted,all,k]
       have ca:worksheet true f.passedGains=some (totals f.passedGains 1,totals f.passedGains 3,0):=by
         simp [worksheet,all]
       exact ⟨(entered ..).mpr (liftRule .amounts us),(entered ..).mpr (liftRule .amounts ca)⟩
     · simp [converted,k]
 · intro h;exact (only_character ..).mpr h.1
end TaxLaw.StockExclusionLaw
