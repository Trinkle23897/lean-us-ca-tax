import TaxLaw.AcquisitionRestraints
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- §279(b)–(f), RTC §24438. Resolve net bank adjustments and
    (g) group membership as of the measuring day. Dollar amounts
    here use three full years of earnings, after the statutory
    addbacks and without rounding the annual average. -/
structure DebtTests where
   moneyAndAdjustedAssetBasis : Nat
   indebtedness : Nat
   issuerAdjustedProfitsThreeYears : Int
   issuerAnnualInterest : Nat
   controlOrSubstantiallyAllProperty : Bool
   acquiredAdjustedProfitsThreeYears : Int
   acquiredAnnualInterest : Nat
   deriving Repr,ToJson,FromJson

def threeProfits (d : DebtTests) :=
    d.issuerAdjustedProfitsThreeYears + if d.controlOrSubstantiallyAllProperty then
       d.acquiredAdjustedProfitsThreeYears else 0
def currentInterest (d : DebtTests) :=
    d.issuerAnnualInterest+if d.controlOrSubstantiallyAllProperty then d.acquiredAnnualInterest else 0
def failsDebtTest (d : DebtTests) :=
   (d.indebtedness:Int)>2*((d.moneyAndAdjustedAssetBasis:Int)-d.indebtedness) ||
     threeProfits d≤9*(currentInterest d:Int)

theorem two_and_three_tests (d : DebtTests) :
    failsDebtTest d ↔ 3*d.indebtedness>2*d.moneyAndAdjustedAssetBasis ∨
     threeProfits d≤9*(currentInterest d:Int) := by
    simp [failsDebtTest];omega

inductive PropertyPurchase where
   | stock (nonrecognitionWithControlAfter existedAndNotControlledBefore : Bool)
       (maxVotingBpsBeforeYearClose votingBpsUnderStateLaw : Nat)
   | tradeAssets (valueUnderPlan totalNoncashTradeValue : Nat)
   deriving Repr,ToJson,FromJson

def financing : PropertyPurchase → Bool
   | .stock non prior _ _ => !non || prior
   | .tradeAssets v total => decide (0<total ∧ 2*total≤3*v)

def properHoldings (s : Bool) : PropertyPurchase → Bool
   | .stock _ _ us ca => decide (500≤(if s then ca else us))
   | .tradeAssets .. => true

inductive DebtState where
   | unclassified
   | issuerOnly (cleanYears : Nat)
   | bothCompanies (cleanYears : Nat)
   | released
   deriving Repr,DecidableEq,ToJson,FromJson

def priorClean : DebtState → Nat
   | .issuerOnly n | .bothCompanies n => n
   | _ => 0

structure TestYear where
   carriedFromLastYear : DebtState
   originalIssueForOtherwiseEligiblePurchaseAfter1970 : Bool
   acquisition : PropertyPurchase
   subordinatedToTradeClaimsOrSubstantialUnsecuredDebt : Bool
   convertibleIntoIssuerOrAccompaniedByOption : Bool
   substantiallyForeignTargetThreeYearException : Bool
   issueYearOfAnyQualifyingDebtForThisTarget : Bool
   tests : DebtTests
   deriving Repr,ToJson,FromJson

def passesShape (b : TestYear) :=
   b.originalIssueForOtherwiseEligiblePurchaseAfter1970 && financing b.acquisition &&
     b.subordinatedToTradeClaimsOrSubstantialUnsecuredDebt &&
     b.convertibleIntoIssuerOrAccompaniedByOption && !b.substantiallyForeignTargetThreeYearException

def isFirstCombined (b : TestYear) :=
    match b.carriedFromLastYear with
    | .issuerOnly _ => b.tests.controlOrSubstantiallyAllProperty
    | _ => false

def positionsOK (b : TestYear) :=
    priorClean b.carriedFromLastYear<3 &&
    (passesShape b || b.carriedFromLastYear==.unclassified) &&
    match b.acquisition with
     | .stock _ _ m n => m≤10000 && n≤10000
     | .tradeAssets a t => a≤t

def nextState (b : TestYear) (clean : Nat) : DebtState :=
    if clean≥3 then .released
    else if b.tests.controlOrSubstantiallyAllProperty then .bothCompanies clean
    else match b.carriedFromLastYear with
       | .bothCompanies _ => .bothCompanies clean
       | _ => .issuerOnly clean

/-- First component is this year's status. Second is next year's
    inherited classification. A mere extension or refinance does
    not count as a new issue. Previously classified stock loans
    with changing ownership are held for review. -/
def testAtClose (s : Bool) (b : TestYear) : Option (Bool × DebtState) :=
   if !positionsOK b then none else
   if b.carriedFromLastYear==.released then some (false,.released)
   else if b.carriedFromLastYear==.unclassified then
      if passesShape b && properHoldings s b.acquisition &&
         b.issueYearOfAnyQualifyingDebtForThisTarget && failsDebtTest b.tests
      then some (true,nextState b 0) else some (false,.unclassified)
   else if !properHoldings s b.acquisition then none
   else if failsDebtTest b.tests then some (true,nextState b 0)
   else if isFirstCombined b then some (false,.released)
   else some (true,nextState b (priorClean b.carriedFromLastYear+1))

def coverageBegins (s : Bool) (b : TestYear) :=
    b.issueYearOfAnyQualifyingDebtForThisTarget ∧ properHoldings s b.acquisition ∧
     failsDebtTest b.tests ∧ passesShape b
    deriving Decidable

def resultOnRetest (b : TestYear) :=
   if !failsDebtTest b.tests && isFirstCombined b then (false,DebtState.released)
   else (true,nextState b (if failsDebtTest b.tests then 0 else 1+priorClean b.carriedFromLastYear))

theorem onset_and_release (s : Bool) (b : TestYear) (r : Bool × DebtState) :
    testAtClose s b=some r ↔ positionsOK b ∧
     ((b.carriedFromLastYear=.released ∧ r=(false,.released)) ∨
      (b.carriedFromLastYear=.unclassified ∧
         r=(if coverageBegins s b then (true,nextState b 0) else (false,.unclassified))) ∨
      (b.carriedFromLastYear≠.released ∧ b.carriedFromLastYear≠.unclassified ∧
        properHoldings s b.acquisition ∧ r=resultOnRetest b)) := by
   cases g : b.carriedFromLastYear <;>
     simp [testAtClose,resultOnRetest,g,coverageBegins,Nat.add_comm] <;> grind

theorem third_clean_year_still_included (s : Bool) (b : TestYear)
   (proper : positionsOK b) (shares : properHoldings s b.acquisition)
   (clean : ¬failsDebtTest b.tests) (previous : priorClean b.carriedFromLastYear=2)
   (sameGroup : ¬isFirstCombined b) : testAtClose s b=some (true,.released) := by
   apply (onset_and_release ..).mpr
   have ne : b.carriedFromLastYear≠.released ∧ b.carriedFromLastYear≠.unclassified := by
      cases e : b.carriedFromLastYear <;> simp [e,priorClean] at previous ⊢
   exact ⟨proper,.inr (.inr ⟨ne.1,ne.2,shares,by simp [resultOnRetest,clean,sameGroup,previous,nextState]⟩)⟩

def closeOn (next : DebtState) (combined : Bool) : TestYear :=
    ⟨next,true,.stock false true 500 500,true,true,false,true,
       ⟨30000000,20000000,10000000,1100000,combined,30000000,2000000⟩⟩
end TaxLaw.CompanyGroupLaw
