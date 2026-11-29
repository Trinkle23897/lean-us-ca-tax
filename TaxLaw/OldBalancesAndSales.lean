import TaxLaw.CarryRules
namespace TaxLaw.CarryLaw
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
def usedYears : List Code := [.exchanges,.terms,.noBack,.companyBar,.federal,.personal,.companies,
 .yearsPI,.yearsCo,.currentPI,.currentCo,.timing,.split]
def olderTexts : List Code := [.pastPI,.pastCo,.earlier461]
open Capital Periods
def onSale (g : Gains) (f : TaxCode.Individual.Filing) : Exchanges :=
 ⟨false,f==.mfs,g.short.toNat+g.long.toNat,(-g.short).toNat+(-g.long).toNat⟩
theorem net_exchanges (g : Gains) (f : TaxCode.Individual.Filing) :
 let s:=onSale g f
 Gives .exchanges (.limits s) (.limits (allowedLoss s)) ∧
 (s.recognizedGains:Int)-allowedLoss s=g.taxed f := by
 constructor
 · rw [entered];rfl
 · have v:=History.personal_limit f (g.short.toNat+g.long.toNat) ((-g.short).toNat+(-g.long).toNat)
   simp only [onSale,allowedLoss,Gains.taxed] at *
   omega
def stockLossAt (x : StocksAndNOL) (raw : Int) : PersonLoss :=
 let z:ContractYear:=⟨0,0,0⟩
 ⟨x.filing,x.market,raw,0,false,false,0,⟨z,z,z⟩⟩
theorem ordinary_fifths (ca : Bool) (x : StocksAndNOL) (raw : Int) :
 let use:=person ca (stockLossAt x raw)
 let g:=x.market.carry x.filing raw
 use.backDollars.sum=0 ∧ use.nextFifths.short=5*g.short ∧ use.nextFifths.long=5*g.long := by
 dsimp only
 rw [History.character_order]
 simp [person,stockLossAt,backAllowed,afterCarryback,Window.sum,fractions,History.unabsorbed,PersonLoss.basis]
 omega
def StockTaxAndCarry (x : StocksAndNOL) (r : StockBooks) :=
 let s:=onSale x.market x.filing
 let endYear:=lines x r.owner
 let q:=stockLossAt x endYear.federal.beforeFloor
 let b:=stockLossAt x endYear.california.agiLessDeductions
 let u:=person false q
 let c:=person true b
 let g:=r.remainingCapital.federal
 ∃ p, ReportedBooks x p r ∧
 Gives .exchanges (.limits s) (.limits (allowedLoss s)) ∧
 Gives .federal (.netOperating (claimF x p)) (.netOperating r.federalLimits) ∧
 Gives .personal (.modified (claimC x p)) (.modified (capacityCA (claimC x p))) ∧
 Gives .terms (.holder q) (.holder u) ∧ Gives .noBack (.holder b) (.holder c) ∧
 Loss.debited r.operating.federal.use=min r.federalLimits.modifiedIncomeForUse x.federal.remaining ∧
 r.operating.california.canDeduct=min (capacityCA (claimC x p)) (Loss.balance x.california) ∧
 u.nextFifths.short=5*g.short ∧ u.nextFifths.long=5*g.long ∧
 c.backDollars.sum=0 ∧ c.nextFifths.short+c.nextFifths.long=5*(r.remainingCapital.california:Int)
theorem oldLossAndSale (x : StocksAndNOL) (v : StockBooks) (ok : stocksAndLoss x=.ok v) :
 StockTaxAndCarry x v := by
 obtain ⟨p,a⟩:=(the_two_returns x v).mp ok
 have amounts:= actual_vs_used x p v a
 have u:=ordinary_fifths false x (lines x v.owner).federal.beforeFloor
 have c:=ordinary_fifths true x (lines x v.owner).california.agiLessDeductions
 have q:=a.2.2.2.2.2.2.2
 refine ⟨p,a,(net_exchanges _ _).1,?_,?_,?_,?_,amounts.2.1,amounts.2.2,?_,?_,c.1,?_⟩
 · rw [entered];exact liftRule _ a.2.2.1
 · rw [entered];rfl
 · rw [entered];rfl
 · rw [entered];rfl
 · rw [q];exact u.2.1
 · rw [q];exact u.2.2
 · let raw:=(lines x v.owner).california.agiLessDeductions
   let g:=x.market.carry x.filing raw
   have s:=after_state x.market x.filing raw
   have t:=after_federal x.market x.filing raw
   have l:0≤g.short+g.long:=by simp only [g,Gains.carry]; omega
   have h:(g.short+g.long)=(History.stateLoss x.filing ⟨x.market.short+x.market.long,raw⟩:Int):= by
    change CapitalAfter _ _ _ (g.short+g.long).toNat at t
    unfold CapitalAfter at s t;omega
   rw [q,c.2.1,c.2.2]
   change 5*g.short+5*g.long=5*(History.stateLoss x.filing ⟨x.market.short+x.market.long,raw⟩:Int)
   omega
end TaxLaw.CarryLaw
