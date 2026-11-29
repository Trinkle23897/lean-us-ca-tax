import TaxLaw.StateSuspensions
namespace TaxLaw.CarryLaw
open Lean
open Loss
/-- FMV at the end of the first year of use, including intangible
    assets. Gifts, divorce, inheritance and changes of form count.
    A related user means §267 OR §318. Include inventory acquired
    from the seller only if still §1221(a)(1) in the acquirer's hands. -/
structure Acquired where
 existingEnterprise23101 : Bool
 usedByBuyer : Bool
 usedBy267Or318 : Bool
 inventorySeller : Bool
 inventoryBuyer : Bool
 fmvAtFirstUseYearEnd : Nat
 deriving ToJson,FromJson,Repr
def countsFor20 (x : Acquired) :=
 if x.existingEnterprise23101 && (x.usedByBuyer || x.usedBy267Or318) &&
    (!x.inventorySeller || x.inventoryBuyer) then x.fmvAtFirstUseYearEnd else 0
theorem asset_filter (x : Acquired) (n : Nat) :
 some (countsFor20 x)=some n ↔
 n=if x.existingEnterprise23101 ∧ (x.usedByBuyer ∨ x.usedBy267Or318) ∧
      (x.inventorySeller→x.inventoryBuyer) then x.fmvAtFirstUseYearEnd else 0 := by
 simp [countsFor20];grind

structure Venture where
 year : Nat
 startedHere : Nat
 assets : List Acquired
 totalFMV : Nat
 sameDivisionHerePresentOrInLast36Months : Bool
 engagedInQualifyingBioActivities : Bool
 sicCode : Nat
 anyFDAApproval : Bool
 receiptsAfterReturnsAndAllowances : Nat
 factsAtBusinessLevel : Bool
 deriving ToJson,FromJson,Repr
def businessFacts (x : Venture) : Business :=
 ⟨x.year,x.startedHere,(x.assets.map countsFor20).sum,x.totalFMV,
  x.sameDivisionHerePresentOrInLast36Months,
  x.engagedInQualifyingBioActivities && 2833≤x.sicCode && x.sicCode≤2836 && !x.anyFDAApproval,
  x.receiptsAfterReturnsAndAllowances⟩
def NewVenture (x : Venture) :=
 1994≤x.year ∧ x.startedHere≤x.year ∧ x.year<x.startedHere+3 ∧
 ((1994≤x.startedHere ∧ 5*(x.assets.map countsFor20).sum≤x.totalFMV ∧
    ¬x.sameDivisionHerePresentOrInLast36Months) ∨
 (1997≤x.year ∧ x.engagedInQualifyingBioActivities ∧ 2833≤x.sicCode ∧ x.sicCode≤2836 ∧ ¬x.anyFDAApproval))
theorem new_in_state (x : Venture) : firstYears (businessFacts x) ↔ NewVenture x := by
 simp [firstYears]; simp [businessFacts,NewVenture,and_assoc]
def classifyFirm (x : Venture) :=
 if x.factsAtBusinessLevel && (x.assets.map countsFor20).sum≤x.totalFMV && x.startedHere≤x.year
 then some (vintageClass (businessFacts x)) else none
theorem new_takes_priority (x : Venture) (n : Nat) :
 classifyFirm x=some n ↔
 x.factsAtBusinessLevel ∧ (x.assets.map countsFor20).sum≤x.totalFMV ∧ x.startedHere≤x.year ∧
 ((NewVenture x ∧ n=1) ∨
 (¬NewVenture x ∧ 1994≤x.year ∧ x.receiptsAfterReturnsAndAllowances<1000000 ∧ n=2) ∨
 (¬NewVenture x ∧ (x.year<1994 ∨ x.receiptsAfterReturnsAndAllowances≥1000000) ∧ n=0)) := by
 by_cases h:firstYears (businessFacts x)=true <;>
  simp [classifyFirm,vintageClass,←new_in_state,h] <;> (try simp [businessFacts]) <;>grind
def newCompany (p : Nat) : Venture :=
 ⟨1999,1998,[⟨true,false,true,false,false,p⟩,⟨true,true,false,true,false,1300⟩],
 100000,false,false,0,false,860000,true⟩

-- The 1991 extension refers to historical §.3, NOT the 2002
-- suspension in the current text. Require a separate historic denial.
structure Bankruptcy where
 year : Nat
 corporationUnderCourtBefore1994 : Bool
 notLaterThanLastCorporateCourtYear : Bool
 reorganization368a1GAssets : Bool
 title11DuringYearAndLossBeforeExit : Bool
 prior1991DeductionDenied : Bool
 deriving Repr,ToJson,FromJson
def tenYears (corp : Bool) (x : Bankruptcy) :=
 if corp then (x.corporationUnderCourtBefore1994 && x.notLaterThanLastCorporateCourtYear) ||
               x.reorganization368a1GAssets
 else x.title11DuringYearAndLossBeforeExit
def years91 (x : Bankruptcy) := if x.prior1991DeductionDenied then min 2 (1992-x.year) else 0
def prior92 (corp : Bool) (x : Bankruptcy) :=
 if 1987≤x.year ∧ x.year<1994 then
   some (caPeriod x.year 0 (tenYears corp x)+years91 x) else none
def UnderCourt (c : Bool) (x : Bankruptcy) :=
 (c ∧ ((x.corporationUnderCourtBefore1994 ∧ x.notLaterThanLastCorporateCourtYear) ∨ x.reorganization368a1GAssets)) ∨
 (¬c ∧ x.title11DuringYearAndLossBeforeExit)
theorem under_insolvency (corp : Bool) (x : Bankruptcy) (n : Nat) :
 prior92 corp x=some n ↔ 1987≤x.year ∧ x.year≤1993 ∧
 (UnderCourt corp x → n=10+years91 x) ∧ (¬UnderCourt corp x → n=5+years91 x) := by
 have ok:tenYears corp x↔UnderCourt corp x:=by cases corp <;>simp [tenYears,UnderCourt]
 simp only [prior92,caPeriod,Bool.and_eq_true,decide_eq_true_eq,ok]; grind
def estate91 : Bankruptcy := ⟨1991,true,true,false,false,true⟩
end TaxLaw.CarryLaw
