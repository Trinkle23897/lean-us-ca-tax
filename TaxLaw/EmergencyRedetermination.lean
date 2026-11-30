import TaxLaw.OrdinaryRedetermination
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open California.Statute (plusDays)
inductive RequestFor where
  | amountExcessive | saleWouldCauseIrreparableInjury | releaseOfProperty | stayOfCollection
  deriving Repr, ToJson, FromJson
structure Application where
  atDay : Date
  inWritingWithFactualAndLegalGrounds : Bool
  purposes : List RequestFor
  goodCauseForLateApplication : Bool
  deriving Repr, ToJson, FromJson

structure Expedited where
  notice : Delivery
  paidInFull : Option Date
  conformingPetition : Option Date
  necessarySecurityCents : Nat
  amountDeposited : Nat
  depositDay : Option Date
  hearing : Option Application
  deriving Repr, ToJson, FromJson

def protectedByDeposit (q : Expedited) (d : Date) :=
  q.necessarySecurityCents == 0 ||
  q.necessarySecurityCents≤q.amountDeposited && onTime d (plusDays 10 d) q.depositDay

def timelyChallenge (q : Expedited) (d : Date) :=
  onTime d (plusDays 10 d) q.conformingPetition && protectedByDeposit q d

def twoDates (x : Expedited) (d : Date) :=
  [x.paidInFull,x.conformingPetition,x.depositDay].all fun opt =>
    !opt.any (fun day => !day.valid || day.stamp<d.stamp)

inductive JeopardyOrder where
  | lateBalanceFinal (day : Date) (payPenaltyInterest6591 : Bool)
  | noAutomaticDefault
  | petition (due : Date) (sufficientDeposit timelyAndAcceptable stayPendingPetition : Bool)
  | noApplication
  | noTimelyRight
  | mayAllowLateHearing
  | timelyHearing (limit : Date) (noSecurityToApply saleStayedWhilePending
       otherCollectionStayed considerLateSecurity : Bool)
  deriving Repr, ToJson, DecidableEq

def hearingResult (q : Expedited) (d : Date) : Option (Resolution JeopardyOrder) := do
  if let some a := q.hearing then
    guard (a.atDay.valid && d.stamp≤a.atDay.stamp)
    let conforming := a.inWritingWithFactualAndLegalGrounds && !a.purposes.isEmpty
    let endDate := plusDays 30 d
    let covered := protectedByDeposit q d
    let reviewLate := !covered && q.necessarySecurityCents≤q.amountDeposited && q.depositDay.isSome
    let overdue := if a.goodCauseForLateApplication then JeopardyOrder.mayAllowLateHearing else .noTimelyRight
    return ⟨conforming,endDate.stamp<a.atDay.stamp,.noTimelyRight,
             .timelyHearing endDate true true covered reviewLate,overdue⟩
  return .onlyWhen false .noApplication .noTimelyRight

-- §6537 default applies independently of an administrative hearing.
-- §6538 and 18 CCR 35026 require the specified security for a petition.
def urgentLaw (k : String) (q : Expedited) : Option (Resolution JeopardyOrder) := do
  guard (q.notice.purpose == .jeopardy)
  let day ← officialDay q.notice
  guard (twoDates q day && (q.amountDeposited==0 || q.depositDay.isSome))
  let due := plusDays 10 day
  let petition := timelyChallenge q day
  if k="6537" then
    return ⟨!onTime day due q.paidInFull,petition,.noAutomaticDefault,
            .lateBalanceFinal due true,.noAutomaticDefault⟩
  if k="6538" then
    return .onlyWhen true .noAutomaticDefault (.petition due (protectedByDeposit q day) petition petition)
  guard (k=="6538.5")
  hearingResult q day

theorem hearing_alone_does_not_change_finality (q : Expedited) (hearing : Option Application) :
    resolve (urgentLaw "6537") {q with hearing}=resolve (urgentLaw "6537") q := by
  rfl

def exampleApplication : Application :=
  ⟨⟨2025,7,31⟩,true,[.amountExcessive,.stayOfCollection],false⟩

def securityCase (deposit : Nat) : Expedited :=
  ⟨⟨.jeopardy,true,.personallyProperIncludingCorporateDesignee ⟨2025,7,1⟩,false⟩,
    none,some ⟨2025,7,11⟩,100000,deposit,some ⟨2025,7,11⟩,some exampleApplication⟩

set_option maxRecDepth 16000 in
theorem deficient_by_cent :
  resolve (urgentLaw "6537") (securityCase 99999)=some (.lateBalanceFinal ⟨2025,7,11⟩ true) ∧
  resolve (urgentLaw "6537") (securityCase 100000)=some .noAutomaticDefault ∧
  resolve (urgentLaw "6538.5") (securityCase 99999)=
     some (.timelyHearing ⟨2025,7,31⟩ true true false false) ∧
  resolve (urgentLaw "6538.5") (securityCase 100000)=
     some (.timelyHearing ⟨2025,7,31⟩ true true true false) := by decide +kernel

theorem independent_review_routes (k : String) (x : Expedited) (v : JeopardyOrder) :
    resolve (urgentLaw k) x=some v ↔ permits (urgentLaw k) x v :=
  prescribed_effect (urgentLaw k) x v
end TaxLaw.ReturnsAndCollectionLaw
