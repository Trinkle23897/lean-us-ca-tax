import TaxLaw.ServicesForPublicPurposes
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- Denial of the pass-on-of-profits ground only. A separate
    organization's conduct of business under RTC §23702(a)
    is tested independently of its primary purpose. -/
structure Recipient where
   exemptHere501Or23701 : Bool
   exemptFederally501 : Bool
   deriving Repr,ToJson,FromJson

structure ConductingProfits where
   recipients : List Recipient
   allProfitsPayableToThese : Bool
   primaryPurposeTradeForProfit : Bool
   businessConductedSeparately : Bool
   rentsExcludedHere512b3Or23732 : Bool
   substantiallyAllWorkUncompensated : Bool
   sellsGoodsSubstantiallyAllContributed : Bool
   deriving Repr,ToJson,FromJson

def passOn (ca : Bool) (x : ConductingProfits) :=
   let regular := x.primaryPurposeTradeForProfit && x.recipients.all (·.exemptHere501Or23701)
   let separate := ca && x.businessConductedSeparately &&
     x.recipients.all (fun r => r.exemptHere501Or23701 || r.exemptFederally501)
   x.allProfitsPayableToThese && !x.recipients.isEmpty && (regular || separate)

def exemptOperation (x : ConductingProfits) :=
   x.rentsExcludedHere512b3Or23732 || x.substantiallyAllWorkUncompensated ||
     x.sellsGoodsSubstantiallyAllContributed

def feeder (ca : Bool) (x : ConductingProfits) := passOn ca x && !exemptOperation x

theorem profit_ground_denied (ca : Bool) (x : ConductingProfits) (v : Bool) :
   some (feeder ca x)=some v ↔
   (v ↔ x.allProfitsPayableToThese ∧ x.recipients≠[] ∧
     ((x.primaryPurposeTradeForProfit ∧ ∀ r∈x.recipients,r.exemptHere501Or23701=true) ∨
      (ca ∧ x.businessConductedSeparately ∧
        ∀ r∈x.recipients, r.exemptHere501Or23701 ∨ r.exemptFederally501)) ∧
     ¬x.rentsExcludedHere512b3Or23732 ∧ ¬x.substantiallyAllWorkUncompensated ∧
       ¬x.sellsGoodsSubstantiallyAllContributed) := by
    cases v <;> simp [feeder,passOn,List.all_eq_true,exemptOperation] <;> grind

structure LobbyLoss where
   onceExemptOrDeterminedExemptClass3 : Bool
   ceasedClass3ForLobbying : Bool
   ceasedClass3ForIntervention : Bool
   disqualified501h5ImmediatelyBeforeFirstLoss : Bool
   deriving Repr,ToJson,FromJson

def politicalBar (x : LobbyLoss) :=
  TaxExempt.notWelfare ⟨x.onceExemptOrDeterminedExemptClass3,
     x.ceasedClass3ForLobbying || x.ceasedClass3ForIntervention,
     x.disqualified501h5ImmediatelyBeforeFirstLoss⟩

theorem later_welfare_status_barred (x : LobbyLoss) (v : Bool) :
   some (politicalBar x)=some v ↔
    (v ↔ x.onceExemptOrDeterminedExemptClass3 ∧
       (x.ceasedClass3ForLobbying ∨ x.ceasedClass3ForIntervention) ∧
       ¬x.disqualified501h5ImmediatelyBeforeFirstLoss) := by
   simp [politicalBar,TaxExempt.notWelfare];grind

/-- Days from a common origin. Any transitional exception is
    established before this §506 procedure is invoked. -/
structure SocialNotice where
   organization501c4 : Bool
   establishedDay : Nat
   daysGrantedForReasonableCause : Nat
   receiptDay : Option Nat
   prescribedManner : Bool
   identityAddressTIN : Bool
   dateAndState : Bool
   statementOfPurpose : Bool
   requestsDetermination : Bool
   deriving Repr,ToJson,FromJson

def asRequired (x : SocialNotice) :=
    x.prescribedManner && x.identityAddressTIN && x.dateAndState && x.statementOfPurpose

def lastNotice (x : SocialNotice) :=
    x.establishedDay+60+x.daysGrantedForReasonableCause

structure Timetable where
   lastNotificationDay : Option Nat
   timelyRequiredNotice : Bool
   reasonableUserFeeRequired : Bool
   acknowledgeBy : Option Nat
   mayIssueDeterminationAndRequestTreatedAsApplication6104 : Bool
   deriving Repr,ToJson,DecidableEq

def civicTimetable (x : SocialNotice) : Timetable :=
    let full := x.organization501c4 && asRequired x
    ⟨if x.organization501c4 then some (lastNotice x) else none,
     full && x.receiptDay.any (fun d => x.establishedDay≤d && d≤lastNotice x),x.organization501c4,
     if full then x.receiptDay.map (·+60) else none,x.requestsDetermination⟩

theorem two_sixty_day_periods (x : SocialNotice) (v : Timetable) :
   some (civicTimetable x)=some v ↔
   v.lastNotificationDay=(if x.organization501c4 then
       some (x.establishedDay+60+x.daysGrantedForReasonableCause) else none) ∧
   (v.timelyRequiredNotice ↔ x.prescribedManner ∧ x.identityAddressTIN ∧ x.dateAndState ∧ x.statementOfPurpose ∧
       ∃ day last,x.receiptDay=some day ∧ v.lastNotificationDay=some last ∧
         x.establishedDay≤day ∧ day≤last) ∧
   v.reasonableUserFeeRequired=x.organization501c4 ∧
   v.acknowledgeBy=(if x.organization501c4 && asRequired x then x.receiptDay.map (·+60) else none) ∧
   v.mayIssueDeterminationAndRequestTreatedAsApplication6104=x.requestsDetermination := by
    cases v; cases h : x.receiptDay <;> cases s : x.organization501c4 <;>
       simp [civicTimetable,asRequired,lastNotice,h,s] <;> grind

def noticeOn (d : Nat) : SocialNotice := ⟨true,0,5,some d,true,true,true,true,true⟩
end TaxLaw.EntityIncomeLaw
