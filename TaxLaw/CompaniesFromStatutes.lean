import TaxLaw.LocalCaseProof
import TaxLaw.CompanyGroupRules
namespace TaxLaw.CompanyGroupLaw
open Lean
def ask (code : Code) (x : Question) : Given := ⟨code,some true,x⟩

def stated (code : Code) (x : Question) (response : Reply) :=
   consequence (ask code x)=.effect response

theorem applies_to_fact (c : Code) (x : Question) (y : Reply) :
   stated c x y ↔ (findRule c x).result=some y := by
   change LiteralLaw.attach (program c) (some true) x=.effect y ↔ _
   rw [LiteralLaw.complete_effect]
   simp [program,ByText.Group.program,library,(findRule c x).correct y]

def groupSources : List Code := [.federalGroup,.commonGroup,.oneFactor]

def derivedGroup (x : TwoTrades) (v : Elections.Consolidation) :=
    JointAssessment x v ∧
    stated .federalGroup (.votes x.directStock) (.votes v.ownershipFor1504) ∧
    stated .federalGroup (.group (federalChain x))
       (.group (v.ownershipFor1504,Elections.mayJoin (federalChain x),v.filedTogether)) ∧
    (∃ control,stated .commonGroup (.directors x.board) (.directors control) ∧
       stated .commonGroup (.common (californiaDecision x control)) (.common ⟨control,false,v.stateCombined⟩)) ∧
    stated .oneFactor (.single (sharePeriod v.stateCombined x.parent x.subsidiary))
       (.single (some v.reports.1.stateBase)) ∧
    stated .oneFactor (.single (sharePeriod v.stateCombined x.subsidiary x.parent))
       (.single (some v.reports.2.stateBase))

theorem owed_under_both_group_rules (x : TwoTrades) (v : Elections.Consolidation)
     (h : combinedLiability x=.ok v) : derivedGroup x v := by
   have law := two_filing_decisions_one_liability x v h
   refine ⟨law,?_⟩
   obtain ⟨_,voting,accept,⟨k,board,pair⟩,⟨a,_⟩,⟨b,_⟩,_⟩ := law
   refine ⟨?_,?_,⟨k,?_,?_⟩,?_,?_⟩
   all_goals apply (applies_to_fact ..).mpr
   · exact congrArg (Option.map Reply.votes) voting
   · exact congrArg (Option.map Reply.group) accept
   · exact congrArg (Option.map Reply.directors) board
   · exact congrArg (Option.map Reply.common) pair
   · exact congrArg (Option.map Reply.single) a
   · exact congrArg (Option.map Reply.single) b

def publicSources : List Code := [.organizedUS,.organizedState,.taxNotDeducted,.listedRepurchase,.stockExcise]

def issuerAssessment (x : PublicBusiness) (v : PublicReturn) :=
    let n := v.taxes.onePercentUnroundedCents
    accountsReconciled x v ∧
    (∃ a,stated .organizedUS (.yearExpense x.costUS) (.yearExpense a) ∧
        v.organizationalUS=displayedCost a) ∧
    (∃ a,stated .organizedState (.yearExpense x.costCA) (.yearExpense a) ∧
        v.organizationalCA=displayedCost a) ∧
    stated .listedRepurchase (.repurchaser x.considered) (.repurchaser v.attribution) ∧
    stated .listedRepurchase (.purchaseTax (includeMember x v.attribution)) (.purchaseTax n) ∧
    stated .taxNotDeducted (.denied275 (n,.chapter "37")) (.denied275 n) ∧
    stated .stockExcise (.modification (2025,"4501")) (.modification true)

theorem issuer_under_both_acts (x : PublicBusiness) (v : PublicReturn)
    (h : annualPublicTax x=.ok v) : issuerAssessment x v := by
   have law := formation_and_repurchases_on_both_returns x v h
   refine ⟨law,?_⟩
   obtain ⟨_,⟨a,ha,da⟩,⟨b,hb,db⟩,hi,hn,_⟩ := law
   refine ⟨⟨a,?_,da⟩,⟨b,?_,db⟩,?_,?_,?_,?_⟩
   all_goals apply (applies_to_fact ..).mpr
   · exact congrArg (Option.map Reply.yearExpense) ha
   · exact congrArg (Option.map Reply.yearExpense) hb
   · exact congrArg (Option.map Reply.repurchaser) hi
   · exact congrArg (Option.map Reply.purchaseTax) hn
   · rfl
   · rfl
end TaxLaw.CompanyGroupLaw
