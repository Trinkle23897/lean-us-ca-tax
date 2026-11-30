import TaxLaw.DisqualifyingLobbyingTax
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open TaxExempt (Expense)
open EntityIncomeLaw (AdvocacyPayments)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive OutlayKind where
  | direct | grassroots | membersToLegislators | membersToPublic
  | study | requestedAdvice | selfDefense | internal | officialsWithoutLegislativePurpose
  | general | administrative | dedicatedFundraising | independentFundraising
  deriving DecidableEq, Repr, ToJson, FromJson

structure AdvocacyCost where
  purpose : OutlayKind
  amount : Nat
  capitalized : Nat := 0
  straightLineAllowance : Nat := 0
  deriving Repr, ToJson, FromJson

def AdvocacyCost.expense (a : AdvocacyCost) : Expense :=
  let eligible := a.purpose != .dedicatedFundraising && a.purpose != .independentFundraising
  let n := if eligible then a.amount-a.capitalized+a.straightLineAllowance else 0
  let publicIssue := a.purpose==.grassroots || a.purpose==.membersToPublic
  let advocate := publicIssue || a.purpose==.direct || a.purpose==.membersToLegislators
  ⟨n,if advocate then n else 0,if publicIssue then n else 0⟩

def totalAdvocacy (l : List Expense) : Expense :=
  ⟨(l.map (·.purpose)).sum,(l.map (·.advocacy)).sum,(l.map (·.grassroots)).sum⟩

structure LobbyYear where
  taxpayer : AdvocacyPayments
  ownOutlays : List AdvocacyCost
  /-- Common-year figures. For each general affiliate, indicate an effective election. -/
  others : List (Expense × Bool)
  limitedGroup : Option EntityIncomeLaw.JointAdvocacy := none
  boundCongressGrass : Nat := 0
  boundCAGrass : Nat := 0
  precedingThreeUS : List Expense := []
  precedingThreeCA : List Expense := []
  deriving Repr, ToJson, FromJson

def LobbyYear.focal (x : LobbyYear) (ca : Bool) :=
  let extra := (x.limitedGroup.bind (EntityIncomeLaw.additionalLobbying ca)).getD 0
  let grass := min extra (x.boundCongressGrass + if ca then x.boundCAGrass else 0)
  totalAdvocacy (⟨extra,extra,grass⟩::x.ownOutlays.map (·.expense))

structure LobbyBill where
  ownCurrentTax4911Cents : Nat
  groupCurrentTaxCents : Nat
  usFourYearTest : Option TaxExempt.Limits
  caFourYearTest : Option TaxExempt.Limits
  disqualification4912 : EntityIncomeLaw.LobbyLevy
  deriving Repr, DecidableEq, ToJson

def LobbyYear.combined (x : LobbyYear) (ca : Bool) :=
  totalAdvocacy (x.focal ca :: x.others.map (·.1))

def annualLobbyAssessment (x : LobbyYear) : Option LobbyBill := do
  guard (x.limitedGroup.all EntityIncomeLaw.limitedGroup && (x.limitedGroup.isNone || x.others.isEmpty) &&
    x.others.all (fun (a,_) => a.grassroots≤a.advocacy && a.advocacy≤a.purpose) &&
    x.ownOutlays.all (fun y => y.capitalized≤y.amount))
  let elect := x.taxpayer.election501h
  let participating := x.others.filter (·.2)
  let anyElect := elect || !participating.isEmpty
  let own := x.focal false
  let elected := totalAdvocacy ((if elect then [own] else [])++participating.map (·.1))
  let total := x.combined false
  let limit := TaxExempt.allowanceCents total.purpose
  let grassroots := 400*total.grassroots-limit > 400*total.advocacy-4*limit
  let tax := if anyElect then TaxExempt.exciseCents total else 0
  let basis := if grassroots then Expense.grassroots else Expense.advocacy
  let weight := if basis elected>0 then basis else Expense.purpose
  guard (!elect || weight elected>0 || tax==0)
  let charge := if elect && tax>0 then DRD.ratio (weight own) (weight elected) tax else 0
  let compare := fun (ca : Bool) (prior : List Expense) =>
    (TaxExempt.election ⟨x.combined ca,prior,elect,true⟩).toOption
  let fallback := EntityIncomeLaw.levy4912 x.taxpayer
  return ⟨charge,tax,compare false x.precedingThreeUS,compare true x.precedingThreeCA,fallback⟩

def lobbyLossRows (x : LobbyYear) : TradeRows :=
  let y := x.taxpayer
  let q := EntityIncomeLaw.levy4912 y
  let covers := EntityIncomeLaw.beforeExceptions y
  let flag := fun ok => traceIf ok "Excluded from 4912"
  [[ratioIf covers q.organizationCents 100],[ratioIf covers q.separateManagerTaxCents 100],
   [traceIf covers "Previously charitable, disqualified for lobbying"],[flag (EntityIncomeLaw.except4912 y)],
   [flag y.election501h],[flag y.disqualified501h5],[flag y.privateFoundation],
   [valueIf covers y.expendituresWithSameApprovals],[countIf covers (q.liable.filter id).length],
   [traceIf q.jointAndSeveral "Joint and several liability"]]

def lobbyingRows (x : LobbyYear) : TradeRows :=
  let t := annualLobbyAssessment x
  let yes := t.isSome && x.taxpayer.election501h
  let y := x.combined false
  let allowance := TaxExempt.allowanceCents y.purpose
  let a := valueIf yes y.advocacy
  let g := valueIf yes y.grassroots
  let p := valueIf yes y.purpose
  let n := fun kind => valueIf yes (((x.ownOutlays.filter (fun z => z.purpose==kind)).map (·.amount)).sum : Nat)
  let charge := ratioIf yes ((t.map (·.ownCurrentTax4911Cents)).getD 0 : Nat) 100
  let group := traceIf (!x.others.isEmpty) "Aggregated affiliated group"
  let limited := x.limitedGroup.bind (EntityIncomeLaw.additionalLobbying false)
  let excess := ratioIf yes (TaxExempt.excessQuarterCents y) 400
  [[charge],[traceIf yes "501(h) election effective"],[excess],
   [ratioIf yes (100*y.advocacy-allowance : Nat) 100],[ratioIf yes (400*y.grassroots-allowance : Nat) 400],
   [p],[a],[ratioIf yes allowance 100],[g],[ratioIf yes allowance 400],
   [a],[g],[n .direct],[n .study],[n .study],[n .requestedAdvice],[n .selfDefense],[n .internal],
   [n .officialsWithoutLegislativePurpose],[n .direct],[n .direct],[n .membersToLegislators],[n .membersToPublic],
   [p],[p],[p],[n .administrative],[a],[n .dedicatedFundraising,n .independentFundraising],
   [n .dedicatedFundraising],[n .independentFundraising],[a],[a],
   [valueIf yes ((x.ownOutlays.map (·.straightLineAllowance)).sum : Nat)],
   [group],[excess],[charge],[traceIf ((t.bind (·.usFourYearTest)).any (·.denialTriggerUSCA)) "Election ceiling exceeded"],
   [group],[group],[group],[group],[group],[group],[checkIf (!x.others.isEmpty) "Use common group tax year"],
   [traceIf limited.isSome "Charter-only affiliation"],[valueIf limited.isSome (limited.getD 0 : Nat)],
   [traceIf (x.limitedGroup.any (fun z => !z.thisMemberDirectlyOrIndirectlyBindsOtherMembers)) "Evaluate separately"]]

def combinedLobby (elect : Bool) : LobbyYear := {
  taxpayer := EntityIncomeLaw.threeApprovals elect,ownOutlays := [⟨.general,400000,0,0⟩,⟨.membersToPublic,100000,0,0⟩],
  others := [],precedingThreeUS := List.replicate 3 ⟨400000,0,0⟩,precedingThreeCA := List.replicate 3 ⟨400000,0,0⟩}

theorem member_mobilization_counts :
    (annualLobbyAssessment (combinedLobby true)).map (·.ownCurrentTax4911Cents) = some 1875000 := by decide +kernel

theorem election_precludes_separate_manager_levy :
    (annualLobbyAssessment (combinedLobby true)).map (·.disqualification4912.separateManagerTaxCents) = some 0 ∧
    (annualLobbyAssessment (combinedLobby false)).map (·.disqualification4912.separateManagerTaxCents) = some 71000 :=
      by decide +kernel

def lobbyAccountRule (k : String) (x : LobbyYear) : Option (Resolution LobbyBill) := do
  guard (["US:4911","US:4912"].contains k)
  let r ← annualLobbyAssessment x
  return .onlyWhen true r r

theorem lobbyAccount_exact (k : String) (x : LobbyYear) (r : LobbyBill) :
    resolve (lobbyAccountRule k) x = some r ↔ permits (lobbyAccountRule k) x r :=
  prescribed_effect _ _ _

inductive LobbyElectionQuestion where
  | electing (facts : LobbyYear)
  | nonelected (facts : LobbyYear)
  deriving Repr, ToJson, FromJson

def lobbyChargesPlan : LobbyElectionQuestion → Plan TradeEffect
  | .electing x => ⟨"US:4911",lobbyingRows x⟩
  | .nonelected x => ⟨"US:4912",lobbyLossRows x⟩

abbrev lobbyChargesRule := readPlan lobbyChargesPlan
theorem lobbyCharges_cases (k : String) (x : LobbyElectionQuestion) (v : Judgments TradeEffect) :
    resolve (lobbyChargesRule k) x = some v ↔ permits (lobbyChargesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
