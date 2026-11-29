import TaxLaw.FinanceCompanyExcluded
namespace TaxLaw.BarrierLaw
open Lean
open Retained
-- The (b)(2) inputs exclude dividends under (b)(4). Do not
-- copy that adjustment to the separate §542(a) income test.
-- The consolidated column instead excludes (b)(5) dividends.
structure HoldingMember where
 excludedFromPHC : Bool
 adjustedGross : Nat
 externalGross : Nat
 personalOfExternal : Nat
 deriving Repr,FromJson,ToJson
def separateRequired (x : HoldingMember) :=
 x.excludedFromPHC || (x.externalGross>0 && x.adjustedGross≤10*x.externalGross &&
                          4*x.externalGross≤5*x.personalOfExternal)
structure PHC where
 own : HoldingMember
 others : List HoldingMember
 ownGrossIfSeparate : Nat
 ownPersonal : Nat
 consolidatedGross : Nat
 consolidatedPersonal : Nat
 consolidatedFiledOrRequired : Bool
 closeIncluding544 : Bool
 amountsAndMembersConfirmed : Bool
 deriving Repr,FromJson,ToJson
def membersComplete (q : PHC) :=
 q.amountsAndMembersConfirmed && q.ownPersonal≤q.ownGrossIfSeparate &&
 q.consolidatedPersonal≤q.consolidatedGross &&
 (q.own::q.others).all (fun c=>c.personalOfExternal≤c.externalGross && c.externalGross≤c.adjustedGross) &&
 (q.consolidatedFiledOrRequired || q.others.isEmpty)
def testGroup (q : PHC) :=
 q.consolidatedFiledOrRequired && !(q.own::q.others).any separateRequired
def holdingStatus (q : PHC) :=
 let aggregate:=testGroup q
 let gross:=if aggregate then q.consolidatedGross else q.ownGrossIfSeparate
 let ph:=if aggregate then q.consolidatedPersonal else q.ownPersonal
 if membersComplete q && gross>0 then
    some (aggregate,q.closeIncluding544 && !q.own.excludedFromPHC && 3*gross≤5*ph)
 else none
def NotStandalone (q : PHC) :=
 q.consolidatedFiledOrRequired ∧ ∀ m∈q.own::q.others,
   ¬m.excludedFromPHC ∧ (m.externalGross=0 ∨ 10*m.externalGross < m.adjustedGross ∨
      5*m.personalOfExternal < 4*m.externalGross)
theorem two_income_tests (q : PHC) (v : Bool × Bool) :
 holdingStatus q=some v ↔ membersComplete q ∧ (v.1=true ↔ NotStandalone q) ∧
    (if v.1 then q.consolidatedGross>0 else q.ownGrossIfSeparate>0) ∧
    (v.2=true ↔ q.closeIncluding544 ∧ ¬q.own.excludedFromPHC ∧
     (if v.1 then 60*q.consolidatedGross≤100*q.consolidatedPersonal
             else 60*q.ownGrossIfSeparate≤100*q.ownPersonal)):=by
 have h : testGroup q=true ↔ NotStandalone q:=by
    simp only [testGroup,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,NotStandalone]
    simp [separateRequired];grind
 rw [←h]
 rcases v with ⟨a,b⟩
 cases p:testGroup q <;>cases a <;>cases b <;>simp [holdingStatus,p] <;>grind
def incomeGroup (n : Nat) : PHC :=
 ⟨⟨false,200000,120000,80000⟩,[⟨false,300000,30000,n⟩],200000,130000,150000,80000,true,true,true⟩

-- Special case of SBIC. A licence alone does not exclude a
-- corporation if a shareholder holds 5% in a financed concern.
structure Exemption where
 classification : Category
 activeLicensedFundingUnder1958 : Bool
 largestShareInFinancedConcernBP : Nat
 classificationsAndOwnershipConfirmed : Bool
 deriving Repr,FromJson,ToJson
def excludedStatus (x : Exemption) :=
 if x.classificationsAndOwnershipConfirmed && x.largestShareInFinancedConcernBP≤10000 then
   some (match x.classification with
    | .licensedSBIC=>x.activeLicensedFundingUnder1958 && x.largestShareInFinancedConcernBP<500
    | k=>excepted k)
 else none
theorem sbic_and_others (x : Exemption) (v : Bool) :
 excludedStatus x=some v ↔ x.classificationsAndOwnershipConfirmed ∧
 x.largestShareInFinancedConcernBP≤10000 ∧
 (v=true ↔ excepted x.classification ∧
   (x.classification=.licensedSBIC → x.activeLicensedFundingUnder1958 ∧ x.largestShareInFinancedConcernBP<500)):=by
 cases h:x.classification <;>cases v <;>simp [excludedStatus,excepted,h] <;>grind
def sbic (n : Nat) : Exemption:=⟨.licensedSBIC,true,n,true⟩
end TaxLaw.BarrierLaw
