import TaxLaw.QuarterlyBondNotice
namespace TaxLaw.BondLaw
open Lean
structure Registration where
 offeredType : Bool
 longerThanOneYearAtIssue : Bool
 ordinarilyRegistered : Bool
 principalAndInterestTransferOnlyByCompliantBookEntry : Bool
 nominationChainResolved : Bool
 deriving Repr,FromJson,ToJson
def recording (x : Registration) : Option Bool :=
 if !x.offeredType || !x.longerThanOneYearAtIssue then some true
 else if !x.nominationChainResolved then none else
 some (x.ordinarilyRegistered || x.principalAndInterestTransferOnlyByCompliantBookEntry)
theorem books_for_both (x : Registration) (v : Bool) :
 recording x=some v ↔
 if x.offeredType ∧ x.longerThanOneYearAtIssue then
   x.nominationChainResolved ∧ (v ↔ x.ordinarilyRegistered ∨ x.principalAndInterestTransferOnlyByCompliantBookEntry)
 else v=true := by
 simp [recording];grind
structure Costs where
 contingentLegalOrUnderwriting : Bool
 anticipated : Nat
 paidByDay180 : Nat
 deriving Repr,FromJson,ToJson
def counselPaid (c : Costs) :=
 !c.contingentLegalOrUnderwriting && 20*c.paidByDay180≥19*c.anticipated
structure LoanUsage where
 reasonablyExpectedOrIntentional : Bool
 nonpurposeIgnoring148b3 : Bool
 agencyOfIssuer : Bool
 instrumentalityOrSubdivision : Bool
 borrowerGroup : String
 amount : Nat
 deriving Repr,FromJson,ToJson
def poolLoan (z : LoanUsage) :=
 z.amount>0 && z.reasonablyExpectedOrIntentional && !z.nonpurposeIgnoring148b3 &&
 (!z.agencyOfIssuer || z.instrumentalityOrSubdivision)
structure Pool where
 uses : List LoanUsage
 other146CapOrButForRefunding : Bool
 provision143l3 : Bool
 deriving Repr,FromJson,ToJson
def affected (x : Pool) := x.uses.filter poolLoan
def borrowed (x : Pool) := ((affected x).map LoanUsage.amount).sum
def distinct (x : Pool) := ((affected x).map LoanUsage.borrowerGroup).eraseDups.length
def pooledAmount (x : Pool) :=
 if x.other146CapOrButForRefunding || x.provision143l3 || distinct x<2 || borrowed x≤5000000 then 0 else borrowed x
theorem split_out_borrowers (x : Pool) (v : Nat) :
 some (pooledAmount x)=some v ↔
 if borrowed x>5000000 ∧ distinct x≥2 ∧ ¬x.other146CapOrButForRefunding ∧ ¬x.provision143l3
 then v=borrowed x else v=0 := by
 simp [pooledAmount];grind
structure AtHorizon where
 net150 : Nat
 issuanceCostsAndNecessaryBondInterest : Nat
 loansExpectedIgnoringRateAndLawChanges : Nat
 lent : Nat
 redeemedWithin90Days : Nat
 deriving Repr,FromJson,ToJson
def spendable (x : AtHorizon) := x.net150-x.issuanceCostsAndNecessaryBondInterest
def meetsHorizon (x : AtHorizon) (pct : Nat) :=
 let threshold:=pct*spendable x
 threshold≤100*x.loansExpectedIgnoringRateAndLawChanges && threshold≤100*(x.lent+x.redeemedWithin90Days)
structure LoanPlan where
 netAtIssue : Nat
 priorWrittenIdentifiedCommitments : Nat
 stateToSubordinateOrStateWaterFund : Bool
 costs : Costs
 endYearOneFromOriginal : AtHorizon
 endYearThreeFromOriginal : AtHorizon
 deriving Repr,FromJson,ToJson
def meetsPool (x : LoanPlan) :=
 counselPaid x.costs && (x.stateToSubordinateOrStateWaterFund || 10*x.priorWrittenIdentifiedCommitments≥3*x.netAtIssue) &&
 meetsHorizon x.endYearOneFromOriginal 30 && meetsHorizon x.endYearThreeFromOriginal 95
theorem actual_and_promised (x : LoanPlan) (v : Bool) :
 some (meetsPool x)=some v ↔
 let a:=x.endYearOneFromOriginal
 let b:=x.endYearThreeFromOriginal
 (v ↔ ¬x.costs.contingentLegalOrUnderwriting ∧ 100*x.costs.paidByDay180≥95*x.costs.anticipated ∧
 (¬x.stateToSubordinateOrStateWaterFund→100*x.priorWrittenIdentifiedCommitments≥30*x.netAtIssue) ∧
 10*min a.loansExpectedIgnoringRateAndLawChanges (a.lent+a.redeemedWithin90Days)≥3*spendable a ∧
 20*min b.loansExpectedIgnoringRateAndLawChanges (b.lent+b.redeemedWithin90Days)≥19*spendable b) := by
 simp [meetsPool,counselPaid,meetsHorizon,ExclusionLaw.sameAnswer v];grind
def waterPlan (buyback : Nat) : LoanPlan :=
 ⟨6000000,0,true,⟨false,80000,76000⟩,⟨6000000,1000000,1500000,1400000,100000⟩,
    ⟨6200000,1200000,4800000,4740000,buyback⟩⟩
end TaxLaw.BondLaw
