import TaxLaw.CreditTurns
import TaxLaw.TenantTaxBudget
import TaxLaw.RightsOnElection

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure MemberCreditQuery where
  annual : PteLedger.Annual
  memberIndex : Nat
  netAtTurn : Nat
  payableAfterCredits : Nat
  disputed : Option PteLedger.Dispute
  deriving Repr, ToJson, FromJson

def atOwner (later : Bool) (q : MemberCreditQuery) : Option StateOwner.Credit := do
  let a ← MembersLaw.electPeriod later q.annual
  a.result.byOwner[q.memberIndex]?

def memberLines (later : Bool) (q : MemberCreditQuery) : List EstimateLine :=
  let a := q.annual
  let m := a.facts.members[q.memberIndex]?
  let s := MembersLaw.electPeriod later a
  let y := a.period.last.year
  let award := atOwner later q
  let c := award.getD ⟨0,0,0,0⟩
  let elected := s.any (fun p => p.result.bindingElection)
  let qualified := elected && m.any PassThrough.eligibleShare
  let sm := m.any (fun w => w.kind == .individualThroughSMLLC)
  let disregard := sm || m.any (fun w => w.kind == .disallowed)
  let apply := qualified && award.isSome
  let useNow := min c.allowable q.netAtTurn
  let claimNext := c.allowable - useNow
  let begins := a.period.first.year
  let dispute := q.disputed.filter (fun d => d.newerProvision == later && d.establishedCausesOnly)
  let math := dispute.any (fun d => PteLedger.arithmetic later d.why)
  let ground := fun reason => taxLine (math && dispute.any (fun d => reason d.why)) "Ground for arithmetic treatment"
  let regulation := s.isSome
  let add := apply && (later || (y ≥ 2022 && y < 2027))
  [baseLine apply useNow ++
    missingEstimate (PteLedger.operative a && a.laterPart == later && (s.isNone || m.isNone))
      "Verify taxable period, allocations, payment and member",
   taxLine s.isSome "Apply electing entity and consenting owner definitions",
   taxLine elected (if later then "Part 10.4.1 entity" else "Part 10.4 entity"),
   baseLine apply c.grossCredit] ++
  (if later then [baseLine (apply && s.any (fun v => v.result.unpaidFirstCents > 0)) c.computedReduction ++
      baseLine apply c.allowable] else []) ++
  [taxLine qualified "Qualified taxpayer",
   baseLine (qualified && !sm) c.countedIncome,
   taxUnless (elected && disregard) (sm && qualified) "Exclude disregarded entity and its members",
   taxLine (sm && qualified) "Owner-LLC exception",
   taxLine (sm && m.any PassThrough.eligibleShare) "Consenting section 17004 owner other than a partnership",
   taxLine (sm && elected) "LLC held the interest",
   baseLine (apply && claimNext>0) claimNext ++ numbers (apply && claimNext>0) (y+5),
   numbers (apply && begins == StateOwner.lastYear later && a.crossYear18566) y,
   taxLine math "Treat actual disallowance as mathematical error",
   ground PteLedger.Grounds.untimelyUnderB,ground PteLedger.Grounds.overpayment,ground PteLedger.Grounds.noValidElection] ++
  (if later then [ground PteLedger.Grounds.excessAfterCreditReduction] else []) ++
  [taxLine math "Section 19051 assessment procedure for resulting excess tax",
   baseLine add (q.payableAfterCredits+useNow)] ++
  (if later then [] else
   [taxLine add "Chapter 12 addback years",taxLine add "Section 41 inapplicable to addback expansion"]) ++
  [taxLine regulation "FTB may regulate", taxLine regulation "Government Code rulemaking chapter inapplicable"] ++
  (if later then [taxLine a.extended164 "Section 164(b)(6) extension activates credit"] else
   [taxLine regulation "Section 41 small business pandemic relief purpose",
    taxLine (y ≥ 2021 && y < 2027) "2022 amendments",taxLine (y == 2026) "One-year amendment"]) ++
  [quarterDate true (PteLedger.creditRepeal later)]

theorem credit_use_and_five_year_lot (later : Bool) (x : MemberCreditQuery) (c : StateOwner.Credit)
    (h : atOwner later x = some c) :
    c.computedReduction ≤ c.grossCredit ∧
    min c.allowable x.netAtTurn + (c.allowable - x.netAtTurn) = c.allowable := by
  unfold atOwner at h
  cases e : MembersLaw.electPeriod later x.annual with
  | none => simp [e] at h
  | some s =>
    have policy := (MembersLaw.by_period _ _ _).1 e
    have mem : c ∈ s.result.byOwner := List.mem_of_getElem? (by simpa [e] using h)
    exact ⟨policy.2.2.2.1 c mem,by omega⟩

def lateMember (year : Nat) : MemberCreditQuery :=
  let a := MembersLaw.yearWith (year ≥ 2026) year
  ⟨{a with facts := StateOwner.exampleFTB 10000},1,7000,0,none⟩

theorem member_transition :
    atOwner false (lateMember 2025) = none ∧
    (atOwner true (lateMember 2026)).map StateOwner.Credit.allowable = some 8748 ∧
    (atOwner true {(lateMember 2026) with memberIndex := 0}).map StateOwner.Credit.allowable = some 0 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
