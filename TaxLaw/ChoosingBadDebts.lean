import TaxLaw.HoldersAndYears
namespace TaxLaw.DamageLaw
open Lean
-- One local C bank, ordinary loan, no current §481 adjustment.
-- The history includes chargeoffs on this loan. The basis is
-- the remaining basis. FTB consent is independent of federal.
structure LocalNotes where
 note : GivenDebt
 methods : Reserve
 noMethodAdjustmentAndAllOtherAdjustmentsVerified : Bool
 deriving Repr,FromJson,ToJson
def localCreditor (x : LocalNotes) :=
 let d:=x.note
 Financial.institution x.methods.loans.charter && d.bank582a && d.entry.corporate &&
 d.entry.stateFinancialUnder24348 && !d.section165lElectionOnLoss && !d.deductionByReserveMethod &&
 !d.entry.political.partyDebtor && d.priorChargeIncludedInCurrentAmountCA≤d.entry.chargedOffThisYear &&
 x.noMethodAdjustmentAndAllOtherAdjustmentsVerified
structure ClaimLoan where
 reserveMethod : Bool
 thisDebt : DebtCost.Character × Nat
 withPortfolio : Nat
 deriving Repr,DecidableEq,ToJson
def actualDebt (x : LocalNotes) (r : Bool) :=
 {x.note with deductionByReserveMethod:=r}
def allowable (ca : Bool) (x : LocalNotes) : Option ClaimLoan :=
 match addReserve ca x.methods with
 | none=>none
 | some (a,b)=>
   let cost:=badLoan ca (actualDebt x a)
   if cost.1==.ordinary || cost.1==.none then some ⟨a,cost,b+cost.2⟩ else none
def debtClaim (ca : Bool) (x : LocalNotes) (v : ClaimLoan) :=
 let d:=actualDebt x v.reserveMethod
 Gives (if ca then .financialCA else .banks) (.debt d) (.debt v.thisDebt) ∧
 Gives (if ca then .priorLoans else .charge) (.debt d) (.debt v.thisDebt) ∧
 Gives (if ca then .priorLoans else .reserves) (.deduct x.methods)
    (.deduct (v.reserveMethod,v.withPortfolio-v.thisDebt.2)) ∧
 (v.reserveMethod→v.thisDebt=(.none,0)) ∧ (¬v.reserveMethod→v.withPortfolio=v.thisDebt.2)
theorem approved_method (ca : Bool) (x : LocalNotes) (v : ClaimLoan) (h : allowable ca x=some v) :
 debtClaim ca x v := by
 unfold allowable at h
 cases e:addReserve ca x.methods <;>simp only [e] at h <;>try contradiction
 rename_i y
 obtain ⟨a,b⟩:=y
 dsimp only at h
 split at h <;>try contradiction
 cases Option.some.inj h
 have z:¬a→b=0:=by have g:=(experience_method _ _ _).mp e;grind
 have f:a→badLoan ca (actualDebt x a)=(.none,0):=by intro q;simp [actualDebt,q,badLoan]
 unfold debtClaim
 simp only [Nat.add_sub_cancel]
 refine ⟨?_,?_,?_,f,by grind⟩
 · cases ca <;>rw [entered] <;>rfl
 · cases ca <;>rw [entered] <;>rfl
 · cases ca <;>rw [entered] <;>exact liftRule _ e
def preBankTax (a b : ClaimLoan) : EnterpriseLaw.Firm :=
 let f:=EnterpriseLaw.stable ⟨.bank,false⟩
 {f with company:={f.company with
    federalAdjustment:=-(a.withPortfolio:Int),stateAdjustmentBeforeSourcing:=-(b.withPortfolio:Int)}}
structure JustDebts where
 federal : ClaimLoan
 state : ClaimLoan
 taxes : EnterpriseLaw.CompanyResult
 deriving Repr,ToJson
def companyLoans (x : LocalNotes) : Except String JustDebts :=
 match localCreditor x,allowable false x,allowable true x with
 | true,some a,some b=>(EnterpriseLaw.corporation (preBankTax a b)).map fun v=>⟨a,b,v⟩
 | _,_,_=>.error "Confirm eligible domestic C bank and chargeoffs, all required permissions, no duplicate debt, political debts, unrecognized conversion or other adjustments."
def LoanClaims (x : LocalNotes) (v : JustDebts) :=
 Gives .charter (.bank x.methods.loans.charter) (.bank true) ∧
 debtClaim false x v.federal ∧ debtClaim true x v.state ∧ EnterpriseLaw.BothActs (preBankTax v.federal v.state) v.taxes
theorem eachLoan (x : LocalNotes) (v : JustDebts) (ok : companyLoans x=.ok v) :
 LoanClaims x v := by
 unfold companyLoans at ok
 split at ok
 · rename_i a b k u z
   cases t:EnterpriseLaw.corporation (preBankTax a b) <;>simp only [t,Except.map] at ok <;>try contradiction
   cases Except.ok.inj ok
   have g:Financial.institution x.methods.loans.charter:=by simp [localCreditor] at k;grind
   exact ⟨(entered _ _ _).mpr (liftRule _ (congrArg some g)),approved_method _ _ _ u,
          approved_method _ _ _ z,EnterpriseLaw.both_corporate_taxes _ _ t⟩
 · contradiction
def creditor (direct approved : Bool) : LocalNotes :=
 ⟨bankNote true,{fundReserve 500000000 with electInsteadOfDirect:=!direct,FTBapproved:=approved},true⟩
end TaxLaw.DamageLaw
