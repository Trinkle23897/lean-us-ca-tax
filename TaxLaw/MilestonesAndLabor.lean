import TaxLaw.CompetesAppropriation
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives

structure Milestones where
  yearBeginning : Nat
  inPriorityArea : Bool
  committeeApprovedWrittenTerms : Bool
  jointPool : Nat
  allocatedToTaxpayer : Nat
  earned : Nat
  small : Bool
  FTBfindsReviewNeeded : Bool
  possibleBreach : Bool
  approvedTaxRecaptureThisYear : Nat
  capacity : Nat
  deriving Repr,ToJson,FromJson

def agreement (p : Milestones) : Agreement :=
   ⟨p.committeeApprovedWrittenTerms,p.jointPool,p.allocatedToTaxpayer,p.earned,p.small,
    p.FTBfindsReviewNeeded,p.approvedTaxRecaptureThisYear⟩

structure Monitoring where
  priority : Bool
  earned : Allowed
  current : Posting
  reviewRequired : Bool
  tellGOBizDetails : Bool
  addedTax19051 : Nat
  deriving Repr,ToJson,DecidableEq

def afterAgreement (x : Milestones) : Option Monitoring :=
   if 2014≤x.yearBeginning && x.yearBeginning<2035 && approvedAgreement (agreement x) then
      let (credit,examine,assess,_) := compete (agreement x)
      some ⟨x.inPriorityArea,credit,post credit x.capacity 0,examine,x.possibleBreach,assess⟩
   else none

theorem approve_review_assess (x : Milestones) (v : Monitoring) :
    afterAgreement x=some v ↔ 2014≤x.yearBeginning ∧ x.yearBeginning≤2034 ∧
    x.committeeApprovedWrittenTerms ∧ 5*x.allocatedToTaxpayer≤x.jointPool ∧ x.earned≤x.allocatedToTaxpayer ∧
    v.priority=x.inPriorityArea ∧ v.earned=grant x.earned (some 6) ∧
    v.current=⟨min x.capacity x.earned,x.earned-x.capacity,0⟩ ∧
    (v.reviewRequired ↔ ¬x.small ∨ x.FTBfindsReviewNeeded) ∧
    v.tellGOBizDetails=x.possibleBreach ∧ v.addedTax19051=x.approvedTaxRecaptureThisYear := by
  cases v; simp [afterAgreement,compete,approvedAgreement,agreement,post,grant];grind

structure LaborCost where
  californiaServices : Bool
  relatedBP : Nat
  weeklyMinutes : Nat
  salaried515 : Bool
  direct263A : Nat
  deriving Repr,ToJson,FromJson

def directAmount (p : LaborCost) :=
   if p.californiaServices && 8000≤p.relatedBP && (p.salaried515 || 2100≤p.weeklyMinutes)
   then p.direct263A else 0

structure LaborBid where
  yearBeginning : Nat
  programAndSuccessfulBidReduction : Bool
  timelyOriginalAndNoOverlappingCredits : Bool
  primaryOrFirstTier : Bool
  initialPrimeShareBP : Nat
  costs : List LaborCost
  combinedAnnualFTE26000 : Nat
  approvalsOnEarlierDates : Nat
  allClaimsToday : Nat
  deriving Repr,ToJson,FromJson

def laborCandidate (x : LaborBid) :=
   if 2016≤x.yearBeginning && x.yearBeginning≤2030 && x.programAndSuccessfulBidReduction &&
      x.timelyOriginalAndNoOverlappingCredits && x.primaryOrFirstTier && 3500≤x.initialPrimeShareBP
   then DRD.ratio 7 40 (x.costs.map directAmount).sum else 0

def laborOk (x : LaborBid) :=
   x.initialPrimeShareBP≤10000 && x.costs.all (fun c => c.relatedBP≤10000) &&
   x.combinedAnnualFTE26000≤1100*26000 && x.approvalsOnEarlierDates≤bidLimit x.yearBeginning &&
   laborCandidate x≤x.allClaimsToday

/-- Exact same-day pro rata fraction of dollars, before final allocation
    rounding by the FTB. Excess FTE demands require agency apportionment. -/
def laborQueue (x : LaborBid) : Option (Nat × Nat) :=
  if laborOk x then
     let cap := bidLimit x.yearBeginning-x.approvalsOnEarlierDates
     if x.allClaimsToday≤cap then some (laborCandidate x,1)
     else some (laborCandidate x*cap,x.allClaimsToday)
  else none

theorem tie_on_return_date (x : LaborBid) (v : Nat × Nat) :
    laborQueue x=some v ↔ laborOk x ∧
    ((x.allClaimsToday+x.approvalsOnEarlierDates≤bidLimit x.yearBeginning ∧ v=(laborCandidate x,1)) ∨
     (x.allClaimsToday+x.approvalsOnEarlierDates>bidLimit x.yearBeginning ∧
        v.1=laborCandidate x*(bidLimit x.yearBeginning-x.approvalsOnEarlierDates) ∧
        v.2=x.allClaimsToday ∧ v.2>0)) := by
  have before : laborOk x → x.approvalsOnEarlierDates≤bidLimit x.yearBeginning := by simp [laborOk];grind
  cases v; simp [laborQueue];grind

theorem only_direct_wages (p : LaborCost) (v : Nat) :
    some (directAmount p)=some v ↔ Rules.Clauses
       (p.californiaServices ∧ p.relatedBP≥8000) (p.weeklyMinutes<2100 ∧ ¬p.salaried515) 0 p.direct263A 0 v := by
   simp [directAmount,Rules.Clauses];grind

def laborBid (year : Nat) : LaborBid :=
   ⟨year,true,true,true,3500,[⟨true,8000,2100,false,80000⟩],1100*26000,27990000,20000⟩
end TaxLaw.StateCreditLaw
