import TaxLaw.HomeownersAndCommonProperty
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive Political where
  | organization (primarilyReceivesOrSpendsForDefinedFunction : Bool)
  | segregatedFund (underApplicableLaw maintainedByEligibleExemptEntity primaryFunction : Bool)
  | newsletter (maintainedExclusivelyByOfficeholderOrCandidateForOwnNewsletter
      holdsOrElected publiclyAnnounced legallyQualified : Bool)
  deriving Repr,ToJson,FromJson

def politicalStatus : Political → Bool
   | .organization ok => ok
   | .segregatedFund legal sponsor purpose => legal && sponsor && purpose
   | .newsletter maintained official announced eligible => maintained && (official || (announced && eligible))

def forNewsletter : Political → Bool | .newsletter .. => true | _ => false

inductive PoliticalReceipt where
   | contribution | membershipDuesFeesAssessment | eventOrMaterials (ordinaryCourse : Bool)
   | bingoOnlyMeeting513f | other
   deriving Repr,ToJson,FromJson

def eligibleSource (ca : Bool) : PoliticalReceipt → Bool
  | .contribution | .membershipDuesFeesAssessment => true
  | .eventOrMaterials usual => !usual
  | .bingoOnlyMeeting513f => !ca
  | .other => false

structure FundItem where
    source : PoliticalReceipt
    segregatedOnlyForThisFundExemptFunction : Bool
    inPeriodOfFailedRequiredFederalNotice : Bool
    received : Nat
    expensesConnectedWhenTaxable : Nat
    deriving Repr,ToJson,FromJson

def excludedItem (ca : Bool) (line : FundItem) :=
  eligibleSource ca line.source && line.segregatedOnlyForThisFundExemptFunction &&
      (ca || !line.inPeriodOfFailedRequiredFederalNotice)

def fundEarnings (ca : Bool) (d : FundItem) : TaxExempt.Bucket :=
   if excludedItem ca d then ⟨0,0⟩ else ⟨d.received,d.expensesConnectedWhenTaxable⟩

structure PoliticalYear where
    category : Political
    items : List FundItem
    newsOrOtherFunctionAndSegregationDetermined : Bool
    ordinary2025AmountsAllDeductionsAllowedInBoth : Bool
    deriving Repr,ToJson,FromJson

def specialFundDeduction (ca : Bool) (x : PoliticalYear) :=
    TaxExempt.fundAllowance ca (forNewsletter x.category)

def annualFundAssessment (ca : Bool) (x : PoliticalYear) : TaxExempt.Assessment :=
    let totals := amountsFor (x.items.map (fundEarnings ca))
    TaxExempt.politicalAssessment ca (forNewsletter x.category) totals.gross totals.costs

def qualifiedFund (x : PoliticalYear) :=
   x.newsOrOtherFunctionAndSegregationDetermined &&
      x.ordinary2025AmountsAllDeductionsAllowedInBoth && politicalStatus x.category
def politicalIncome (ca : Bool) (x : PoliticalYear) :=
   if qualifiedFund x then some (annualFundAssessment ca x) else none

theorem newsletter_deduction (x : PoliticalYear) :
   specialFundDeduction true x=100 ∧
    (specialFundDeduction false x=0 ↔ forNewsletter x.category) := by
   simp [specialFundDeduction,TaxExempt.fundAllowance]

theorem political_org_amounts (ca : Bool) (x : PoliticalYear) (v : TaxExempt.Assessment) :
   politicalIncome ca x=some v ↔ qualifiedFund x ∧
    let z := amountsFor (x.items.map (fundEarnings ca))
    v.includedGross=z.gross ∧
    v.taxable=z.gross-(z.costs+specialFundDeduction ca x) ∧
    v.rateBP=(if ca then 884 else 2100) ∧
    v.regular=DRD.ratio v.rateBP 10000 v.taxable ∧ (v.incomeReturn ↔ v.taxable>0) := by
    cases v; simp [politicalIncome,annualFundAssessment,TaxExempt.politicalAssessment,specialFundDeduction];grind

def fundReturn (x : PoliticalYear) : Except String TaxExempt.SpecialTax :=
   if !qualifiedFund x then .error "Establish both political or newsletter classifications and separate periods, gross income, connected deductions and notices."
   else .ok (TaxExempt.bothSpecial (politicalIncome false x) (politicalIncome true x))

theorem combined_political_income (x : PoliticalYear) (b : TaxExempt.SpecialTax)
    (h : fundReturn x = .ok b) :
   ∃ f s,politicalIncome false x=some f ∧ politicalIncome true x=some s ∧
     b.federal=some f ∧ b.california=some s ∧ b.bothRegular=some (f.regular+s.regular) := by
   by_cases good : qualifiedFund x
   · simp [fundReturn,politicalIncome,good,TaxExempt.bothSpecial] at *
     grind
   · simp [fundReturn,good] at h

def party (newsletter failed : Bool) : PoliticalYear :=
    ⟨if newsletter then .newsletter true false true true else .organization true,
      [⟨.contribution,true,failed,39000,5300⟩,⟨.other,false,false,1200,200⟩],true,true⟩

/-- The §527(f)(1) inclusion is computed after excluding §511
    items. This is Form 1120-POL, line 17c, before the specific
    deduction. -/
structure PoliticalUse where
   exempt501c : Bool
   directOrIndirectPoliticalExpenditures : Nat
   investmentProceedsOutside511 : Nat
   dispositionGains : Nat
   dispositionLosses : Nat
   deductionsDirectlyRelated : Nat
   deriving Repr,ToJson,FromJson
def politicalUse (s : PoliticalUse) :=
   let net := s.investmentProceedsOutside511+(s.dispositionGains-s.dispositionLosses)-s.deductionsDirectlyRelated
   if s.exempt501c then min net s.directOrIndirectPoliticalExpenditures else 0

theorem exempt_organization_spending (s : PoliticalUse) (n : Nat) :
    some (politicalUse s)=some n ↔
    let net := s.investmentProceedsOutside511+(s.dispositionGains-s.dispositionLosses)-s.deductionsDirectlyRelated
    (¬s.exempt501c ∧ n=0) ∨ (s.exempt501c ∧ n≤net ∧ n≤s.directOrIndirectPoliticalExpenditures ∧
            (n=net ∨ n=s.directOrIndirectPoliticalExpenditures)) := by
    simp [politicalUse];grind
end TaxLaw.EntityIncomeLaw
