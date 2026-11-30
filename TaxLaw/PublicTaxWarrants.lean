import TaxLaw.FranchiseRightsAdministration
import TaxLaw.SalesTaxLiensAndWarrants

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive Agency where
  | board | department | franchiseBoard | controller | attorneyGeneral | court | other
  deriving Repr, DecidableEq, ToJson, FromJson
def agencyName : Agency → String
  | .board => "board" | .department => "department" | .franchiseBoard => "Franchise Tax Board"
  | .controller => "Controller" | .attorneyGeneral => "Attorney General"
  | .court => "court" | .other => "other authority"
inductive Officer where
  | sheriff | marshal | highwayPatrol | other
  deriving Repr, DecidableEq, ToJson, FromJson
def allowedOfficer (patrol : Bool) : Officer → Bool
  | .sheriff | .marshal => true
  | .highwayPatrol => patrol
  | .other => false

structure WarrantTerms where
  authority : Agency
  yearsFromDefault : Nat
  yearsFromLastRecord : Nat
  abstractUnder : Option String
  lienEnforcement : Bool
  mayDirectToPatrol : Bool
structure TaxWarrant where
  principalAgency : Agency
  personallyOrThroughAuthorizedRepresentative : Bool
  collectibleAmountUnderPartCents : Nat
  lienForEnforcement : Bool
  defaultBegan : Option Date
  lastLienNotice7171 : Option Date
  lastRecordedAbstract : Option (String × Date)
  issueDate : Date
  issued : Bool
  directedTo : Officer
  delivered : Option Date
  levied : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson
def qualifyingAbstract (t : WarrantTerms) (w : TaxWarrant) : Option Date := do
  let (ref,d) ← w.lastRecordedAbstract
  guard (some ref == t.abstractUnder)
  return d
def timeFrom (start : Option Date) (years : Nat) (endDay : Date) :=
  years > 0 && endDay.valid && start.any (fun d => d.valid && Procedure.withinMonths d (12*years) endDay)
def warrantClock (t : WarrantTerms) (w : TaxWarrant) :=
  timeFrom w.defaultBegan t.yearsFromDefault w.issueDate ||
  timeFrom w.lastLienNotice7171 t.yearsFromLastRecord w.issueDate ||
  timeFrom (qualifyingAbstract t w) t.yearsFromLastRecord w.issueDate
def canIssueWarrant (t : WarrantTerms) (w : TaxWarrant) :=
  w.principalAgency == t.authority && w.personallyOrThroughAuthorizedRepresentative && w.issueDate.valid &&
    (w.collectibleAmountUnderPartCents > 0 || (t.lienEnforcement && w.lienForEnforcement)) &&
    (t.authority == .franchiseBoard || warrantClock t w)
def levyByDay (w : TaxWarrant) : Option Date := do
  let d ← w.delivered
  guard (d.valid && w.issueDate.valid && w.issueDate.stamp ≤ d.stamp && w.holidays.all Date.valid)
  TraderRights.businessAfter d 5 w.holidays
def executedTimely (w : TaxWarrant) :=
  let endDate := levyByDay w
  w.levied.any fun t =>
    t.valid && w.delivered.any (fun d => d.stamp ≤ t.stamp) && endDate.any (fun d => t.stamp ≤ d.stamp)
def warrantRows (src : String) (t : WarrantTerms) (w : TaxWarrant) : Plan Effect :=
  let issuing := src != "19232" && src != "7882"
  let execution := src != "19231" && src != "7881"
  let approved := canIssueWarrant t w
  let toLevy := execution && w.issued && approved && allowedOfficer t.mayDirectToPatrol w.directedTo
  let due := levyByDay w
  let requireLevy := src == "6776" && toLevy
  ⟨src,[[
    clause (issuing && approved && w.collectibleAmountUnderPartCents > 0) False (.instruction "May issue a warrant to collect this amount, subject to independent collection limits."),
    clause (issuing && approved && w.collectibleAmountUnderPartCents > 0) False (.cents w.collectibleAmountUnderPartCents),
    clause (issuing && approved && t.lienEnforcement && w.lienForEnforcement) False (.instruction "May issue a warrant to enforce this lien."),
    clause (execution && w.issued && !toLevy) False (.review "Verify authority, the collection period and the officer to whom the warrant is directed."),
    clause toLevy False (.instruction "The warrant has the force of a writ of execution. Follow the same levy and sale rules and effects."),
    clause requireLevy False (.instruction "Levy within five working days following receipt."),
    clause (requireLevy && due.isSome) False (.deadline (due.getD w.issueDate)),
    clause (requireLevy && (due.isNone || (w.levied.isSome && !executedTimely w))) False
       (.review "Check receipt, state holidays, levy date and compliance with the five-working-day limit.")]]⟩
def archivedWarrant : TaxWarrant :=
  ⟨.board,true,400000,true,some ⟨2014,7,1⟩,some ⟨2015,7,1⟩,none,
   ⟨2025,7,1⟩,true,.sheriff,none,none,[]⟩
theorem three_and_ten_after_record :
    canIssueWarrant ⟨.board,3,10,none,true,false⟩ archivedWarrant ∧
    canIssueWarrant ⟨.board,3,3,none,true,false⟩ archivedWarrant = false ∧
    canIssueWarrant ⟨.board,3,10,none,true,false⟩ {archivedWarrant with issueDate := ⟨2025,7,2⟩} = false :=
  by decide +kernel

inductive PaymentTime where
  | discretionaryAdvance | requiredAdvanceOrPay | uponCompletion
  deriving DecidableEq
structure ServiceExpenses where
  warrantService : Bool
  officer : Officer
  completed : Bool
  obligorUnderPart : Bool
  similarWritFeesCents : Nat
  commissionsCents : Nat
  otherExpensesCents : Nat
  newspaperPublicationCents : Nat
  newspaperApprovedBy : Option Agency
  deriving Repr, ToJson, FromJson
def ordinaryCosts (q : ServiceExpenses) := q.similarWritFeesCents + q.commissionsCents + q.otherExpensesCents
def warrantCosts (a : Agency) (q : ServiceExpenses) :=
  ordinaryCosts q + if q.newspaperApprovedBy == some a then q.newspaperPublicationCents else 0
def costsPayable (whenDue : PaymentTime) (patrol : Bool) (q : ServiceExpenses) :=
  q.warrantService && allowedOfficer patrol q.officer && (whenDue != .uponCompletion || q.completed)
def costsPaidRows (src : String) (a : Agency) (whenDue : PaymentTime) (patrol : Bool)
    (q : ServiceExpenses) : Plan Effect :=
  let due := costsPayable whenDue patrol q
  let obligation := match whenDue with
    | .discretionaryAdvance => "May pay or advance"
    | .requiredAdvanceOrPay => "Must pay or advance"
    | .uponCompletion => "Must pay upon completion"
  ⟨src,[[clause due False (.instruction (obligation ++ " the fees, commissions and expenses fixed for equivalent writ services.")),
    clause due False (.cents (warrantCosts a q)),
    clause (q.warrantService && q.newspaperPublicationCents > 0) False
       (.instruction ("Only the " ++ agencyName a ++ " approves newspaper publication fees.")),
    clause (q.newspaperPublicationCents > 0 && q.newspaperApprovedBy != some a) False
       (.review "Obtain approval for the excluded newspaper fees.")]]⟩
def expenseDebtRows (src item : String) (a : Agency) (patrol : Bool) (q : ServiceExpenses) : Plan Effect :=
  let due := q.obligorUnderPart && q.warrantService && allowedOfficer patrol q.officer
  ⟨src,[[clause due False (.cents (warrantCosts a q)),
    clause due False (.instruction ("Fees, commissions and expenses bind the obligor. Collect by warrant or another authorized " ++ item ++ " collection procedure."))]]⟩
def serviceExample : ServiceExpenses :=
  ⟨true,.highwayPatrol,false,true,1200,60,150,50,some .court⟩
theorem patrol_and_publication :
    costsPayable .discretionaryAdvance true serviceExample ∧
    costsPayable .uponCompletion true serviceExample = false ∧
    costsPayable .discretionaryAdvance false serviceExample = false ∧
    warrantCosts .board serviceExample = 1410 ∧
    warrantCosts .board {serviceExample with newspaperApprovedBy := some .board} = 1460 := by decide +kernel
end TaxLaw.StateProcedureLaw
