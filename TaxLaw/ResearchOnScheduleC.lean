import TaxLaw.BaseYearSelection
namespace TaxLaw.ExpenseLaw
open Lean
open Research (History Claim Recovery recognized asc)

/-- Calendar owner already deducting California R&E under
    the old method. One domestic trade; foreign research is
    contract cost allocated to that trade. No grant, startup,
    payroll, §59(e), retroactive or deferral election. -/
structure ResearchTrade where
  owner : SoleBusiness
  domestic : Nat
  foreign : Nat
  remainingDomestic2022to24 : Nat
  priorMethod : Recovery
  federalCosts : History
  stateCosts : History
  reducedUS : Bool
  reducedCA : Bool
  esbAverageGross : Nat
  schedulesQualifiedAndElectionsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def ResearchTrade.valid (p : ResearchTrade) :=
 p.schedulesQualifiedAndElectionsConfirmed && p.stateCosts.current≤p.domestic &&
    p.federalCosts.current≤p.domestic &&
    (match p.priorMethod with
    | .existing n => n≤p.remainingDomestic2022to24
    | _ => true)

def usEarned (p : ResearchTrade) :=
 coordinated .federal (.regular,⟨asc false p.federalCosts,p.reducedUS⟩)
def caEarned (p : ResearchTrade) :=
 coordinated .caPerson (.regular,⟨asc true p.stateCosts,p.reducedCA⟩)
def domesticRecovered (p : ResearchTrade) :=
 Research.recovery p.remainingDomestic2022to24 p.priorMethod

def researchAmounts (p : ResearchTrade) : AnnualBusiness :=
 ⟨p.domestic-(usEarned p).reducesExpense+recognized p.foreign 180 6+domesticRecovered p,
  p.domestic-(caEarned p).reducesExpense+p.foreign,
  (usEarned p).earned,(caEarned p).earned,.research (p.esbAverageGross≤50000000)⟩

structure ResearchOwner where
  credit : BusinessReport
  remainingForeignFederalBasis : Nat
  remainingOldDomesticBasis : Nat
  deriving Repr, ToJson

def retainedResearch (p : ResearchTrade) (v : BusinessReport) : ResearchOwner :=
 ⟨v,p.foreign-recognized p.foreign 180 6,p.remainingDomestic2022to24-domesticRecovered p⟩

def researchTrade (p : ResearchTrade) : Except String ResearchOwner :=
 if p.valid then (jointOwner p.owner (researchAmounts p)).map (retainedResearch p)
 else .error "Check eligible research history, prior domestic balance and elections."

theorem cost_credit_bound (ca : Bool) (h : History) : asc ca h ≤ h.current := by
  cases ca <;> cases z : Research.noPrior h <;> simp [asc,z] <;> omega

theorem research_unspent (p : ResearchTrade) (v : BusinessReport) (valid : p.valid) :
 let r := researchAmounts p
 let b := retainedResearch p v
 r.usExpense+(usEarned p).reducesExpense+b.remainingForeignFederalBasis+b.remainingOldDomesticBasis=
    p.domestic+p.foreign+p.remainingDomestic2022to24 ∧
 r.caExpense+(caEarned p).reducesExpense=p.domestic+p.foreign := by
   have reduce (rate : Nat) (o : Research.Offset) :
        (Research.coordinate rate o).reducesExpense≤o.gross := by
     unfold Research.coordinate;split <;> simp
   have u : (usEarned p).reducesExpense≤p.federalCosts.current :=
      Nat.le_trans (reduce _ _) (cost_credit_bound _ _)
   have c : (caEarned p).reducesExpense≤p.stateCosts.current :=
      Nat.le_trans (reduce _ _) (cost_credit_bound _ _)
   have f := recovered_bound p.foreign 180 6
   have start := Research.transition_fits p.remainingDomestic2022to24 p.priorMethod
   simp [ResearchTrade.valid] at valid
   simp only [researchAmounts,retainedResearch,domesticRecovered];omega

theorem filed_research_accounts (p : ResearchTrade) (v : ResearchOwner)
    (ok : researchTrade p=.ok v) :
    let r := researchAmounts p
    v.remainingForeignFederalBasis+v.remainingOldDomesticBasis+r.usExpense+(usEarned p).reducesExpense=
       p.domestic+p.foreign+p.remainingDomestic2022to24 ∧
    r.caExpense+(caEarned p).reducesExpense=p.domestic+p.foreign ∧
    ∃ f g pre, BookOnForms (formedBook f v.credit.owner g (soleBook p.owner r)) v.credit.owner ∧
         AccountedFor p.owner r pre v.credit := by
  unfold researchTrade at ok
  by_cases valid : p.valid <;> simp [valid] at ok
  cases h : jointOwner p.owner (researchAmounts p) with
  | error _ => simp [h,Except.map] at ok
  | ok a =>
    simp [h,Except.map] at ok
    subst v
    obtain ⟨f,g,b,_,_,book,both⟩ := owner_credit_on_both_forms _ _ _ h
    obtain ⟨us,ca⟩ := research_unspent p a valid
    exact ⟨by omega,ca,f,g,b,book,both⟩

def ownerLab (gap reduced : Bool) (period : Recovery := .oneYear) : ResearchTrade :=
 let f := Research.lab gap reduced period
 ⟨⟨350000,180000,0,true⟩,f.domesticResearch,f.foreignResearch,f.priorDomesticFederalBasis,
   f.priorElection,f.usQRE,f.caQRE,f.reducedUS,f.reducedCA,350000,true⟩
end TaxLaw.ExpenseLaw
