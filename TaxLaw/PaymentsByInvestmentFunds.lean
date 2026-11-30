import TaxLaw.DiversificationAndFundRelief
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr,ToJson,FromJson for Funds.PassThrough,Funds.Dividend

/-- Amounts are eligible for transfer, net of §853(e) taxes and
    after bond transition rules. Only valid elections are supplied.
    Returns the fund amount included in the distribution and the
    amount attributable to the shareholder, before their own caps. -/
def fundPassthrough (foreign : Bool) (x : Funds.PassThrough) :=
   if x.closingAssets>0 && x.foreignSecuritiesClosing ≤ x.closingAssets &&
      Funds.qualifiesElection foreign x then some (x.totalPassable,Funds.assigned x) else none

theorem qualifying_and_reported (foreign : Bool) (x : Funds.PassThrough) (v : Nat × Nat) :
   fundPassthrough foreign x=some v ↔
    x.closingAssets>0 ∧ x.foreignSecuritiesClosing≤x.closingAssets ∧
    x.distributionEligible852a ∧ x.elected ∧
    ((foreign ∧ (2*x.foreignSecuritiesClosing>x.closingAssets ∨ x.qualifiedFundOfFunds)) ∨
         (¬foreign ∧ x.ownsEligibleCreditBond)) ∧
    v.1=x.totalPassable ∧ v.2=min v.1 (min x.writtenReportMax x.shareholderProportionAmount) := by
    cases foreign <;> cases v <;> simp [fundPassthrough,Funds.qualifiesElection,Funds.assigned] <;> grind

def passport (foreignAssets : Nat) : Funds.PassThrough :=
   ⟨true,foreignAssets,1000,false,true,true,50000,500,480⟩

def ownerLimits (d : Funds.Dividend) :=
   if d.adjustedGross>0 then some (Funds.eligible d) else none

/-- §852(a) is satisfied and the §854(b) report limits have been
    checked. These are limits before the shareholder holding-period test. -/
theorem dividends_reported (d : Funds.Dividend) (v : Nat × Nat) :
   ownerLimits d=some v ↔ d.adjustedGross>0 ∧
   ((d.gainDividend ∧ v=(0,0)) ∨
     (¬d.gainDividend ∧ v.1=min d.total d.eligibleReported243 ∧
      ((20*d.qualifiedDividendsReceived<19*d.adjustedGross ∧ v.2=min d.total d.qualifiedReported) ∨
       (20*d.qualifiedDividendsReceived≥19*d.adjustedGross ∧ v.2=d.total)))) := by
   cases v; simp [ownerLimits,Funds.eligible]; grind

/-- One post-year payment. Compare to the first following payment
    of the same dividend type for a RIC, or the first regular
    dividend for a REIT. December treatment includes the
    separately established record-date test. -/
def postYear (reit : Bool) (x : Funds.Spill) :=
   if Funds.validSpill x then some (Funds.attributes reit x) else none

theorem declaration_and_payment_year (reit : Bool) (s : Funds.Spill) (v : Nat × Nat) :
   postYear reit s=some v ↔ Funds.validSpill s ∧
    let deadline := s.returnDueWithExtension.stamp
    let timely := s.payment.stamp ≤ s.firstAfterDeclaration.stamp ∧
      ((reit ∧ s.declaration.stamp<deadline) ∨
        (¬reit ∧ s.declaration.stamp ≤ max deadline 20260915))
    (s.deemedDecemberOnRecordDateRule ∧ v=(s.eligiblePaid,2025)) ∨
     (¬s.deemedDecemberOnRecordDateRule ∧ v.2=2026 ∧
       ((timely ∧ v.1=s.specifiedOnReturn) ∨ (¬timely ∧ v.1=0))) := by
   cases reit <;> cases v <;>
     simp [postYear,Funds.attributes,Funds.previousYear,Funds.inTime] <;> grind

theorem deficiency_dividend (p : Funds.Determination) (v : Funds.DividendCorrection) :
   some (Funds.adjust p)=some v ↔
   v.ordinaryLimit=(p.increaseOrdinary-p.deductionIncrease)+p.deductionDecrease ∧
   v.capitalLimit=p.increaseCapital-p.newlyDesignatedCapital ∧
   let eligible := p.qualifiedFundDetermination ∧ ¬p.fraudOrWillfulFailureToFile ∧
     p.paysBeforeClaim ∧ p.paidEligibleAfter≤90 ∧ p.filesAfter≤120 ∧ p.paidEligibleAfter≤p.filesAfter
   (eligible ∧ v.ordinaryAllowed=min p.ordinaryPaid v.ordinaryLimit ∧
       v.capitalAllowed=min p.capitalPaid v.capitalLimit) ∨
    (¬eligible ∧ v.ordinaryAllowed=0 ∧ v.capitalAllowed=0) := by
   cases v; simp [Funds.adjust,Funds.deductionAvailable]; grind
end TaxLaw.EntityIncomeLaw
