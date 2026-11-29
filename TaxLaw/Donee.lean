import TaxLaw.CharityLimit

namespace TaxLaw.Charity
open Lean

inductive Organization where
  | government (publicPurpose : Bool)
  | charity (domestic permittedExclusivePurposes noInurement
      lobbyingPermitted noCampaign trustFundOrFoundation useInside : Bool)
  | warVeterans (domestic noInurement : Bool)
  | lodge (domesticFraternal exclusivePermittedUse : Bool)
  | burial (qualifiedNonProfit noInurement : Bool)
  | chartered501c19
  | disqualified
  deriving DecidableEq, Repr, ToJson, FromJson

def donee (state corporate : Bool) : Organization → Bool
  | .government pub => pub
  | .charity dom purposes privateFree lobby election trust used =>
    dom && purposes && privateFree && lobby && election && (!corporate || !trust || used)
  | .warVeterans dom privateFree => dom && privateFree
  | .lodge dom purpose => !corporate && dom && purpose
  | .burial qualifies noPrivate => qualifies && noPrivate
  | .chartered501c19 => !(corporate && state)
  | .disqualified => false

theorem trust_funds (ca : Bool) (dom p priv lobby campaign inside : Bool) :
    donee ca true (.charity dom p priv lobby campaign true inside) = true ↔
      donee ca false (.charity dom p priv lobby campaign true inside) = true ∧ inside = true := by
  simp [donee]

/-- The labels are substantiated §170(b)(1)(A) statuses. For (iii),(ix),
    the organization is in continuous active joint research with the
    specified partner and has made the five-year expenditure commitment. -/
inductive Classification where
  | church | educational | medical | publicCollegeSupport | governmental | publiclySupported
  | foundationF | public509 | agriculturalResearchOnly | charteredVeterans
  | otherPrivateFoundation | other
  deriving DecidableEq, Repr, ToJson, FromJson

def major (ca forUse : Bool) (d : Classification) :=
  !forUse && d != .other && d != .otherPrivateFoundation &&
     !(ca && d == .agriculturalResearchOnly)

def foundation (operating beforeMarch15FullCorpusWithProof pooled509Rights annualPayout timelyCorpus : Bool) :=
  operating || beforeMarch15FullCorpusWithProof || (pooled509Rights && annualPayout && timelyCorpus)

def sponsor (org : Organization) (typeIIINonIntegrated : Bool) :=
  !typeIIINonIntegrated && match org with
  | .warVeterans .. | .lodge .. | .burial .. => false
  | _ => true

/-- Month/day arithmetic assumes calendar years. Repeated annual
    recognition of one contribution is excluded at intake. -/
def paid2025 (stamp : Nat) (accrualCorporation boardDuringYear electAtFiling : Bool) :=
  (20250101 ≤ stamp && stamp ≤ 20251231) ||
    (accrualCorporation && boardDuringYear && electAtFiling &&
      20260101 ≤ stamp && stamp ≤ 20260415)

def futurePossession (tangibleFutureOrSeverableFixture rightsExpired heldByNonrelated : Bool) :=
  !tangibleFutureOrSeverableFixture || rightsExpired || heldByNonrelated

theorem corporate_window (d : Nat) (a b e : Bool) (later : 20251231 < d) :
    paid2025 d a b e = true ↔ a = true ∧ b = true ∧ e = true ∧ 20260101 ≤ d ∧ d ≤ 20260415 := by
  simp [paid2025,and_assoc,show ¬d ≤ 20251231 by omega]

structure Proofs where
  moneyBankOrDoneeRecord : Bool
  cashOrPropertyDescription : Bool
  goodsAndServicesDisclosure : Bool
  estimateOrReligiousStatementIfRequired : Bool
  received : Option California.Date
  donorFundControlStatement : Bool
  filed : California.Date
  dueIncludingExtension : California.Date
  deriving Repr, ToJson, FromJson

def timely (p : Proofs) :=
  p.received.any (fun d => d.valid && d.stamp ≤ p.filed.stamp && d.stamp ≤ p.dueIncludingExtension.stamp)

def generalReceipt (p : Proofs) :=
  timely p && p.cashOrPropertyDescription && p.goodsAndServicesDisclosure &&
    p.estimateOrReligiousStatementIfRequired

def ordinaryProof (p : Proofs) (money : Bool) (contribution : Nat) :=
  (!money || p.moneyBankOrDoneeRecord) && (contribution < 250 || generalReceipt p)

def advisedProof (state advised allowedSponsor : Bool) (p : Proofs) :=
  state || !advised || (allowedSponsor && timely p && p.donorFundControlStatement)

def substantiated (ca money advised allowedSponsor : Bool) (n : Nat) (u c : Proofs) :=
  let ordinary := if ca then
    (!money || c.moneyBankOrDoneeRecord || u.moneyBankOrDoneeRecord) &&
     (n < 250 || generalReceipt u || generalReceipt c) else ordinaryProof u money n
  ordinary && advisedProof ca advised allowedSponsor u

theorem exclusive_control (u c : Proofs) (money permitted : Bool) (n : Nat)
    (missing : u.donorFundControlStatement = false)
    (common : ordinaryProof u money n = true) :
    substantiated false money true permitted n u c = false ∧
    substantiated true money true permitted n u c = true := by
  simp [substantiated,ordinaryProof,advisedProof,missing] at *
  grind

theorem common_receipt (u c : Proofs) (m advised s : Bool) (n : Nat)
    (size : 250 ≤ n) (us : generalReceipt u = false) (ca : generalReceipt c = false) :
    substantiated true m advised s n u c = false ∧
      substantiated false m advised s n u c = false := by
  simp [substantiated,ordinaryProof,us,ca,show ¬ n < 250 by omega]

structure Appraisal where
  similarItemsClaimAllDonees : Nat
  reasonableCauseNoWillfulNeglect : Bool
  cNotCloselyHeldOrPersonalService : Bool
  describedOnReturn : Bool
  exemptFromAppraisal : Bool
  obtainedAndReportedQualifiedAppraisal : Bool
  attached : Bool
  deriving Repr, ToJson, FromJson

def requiredAppraisal (x : Appraisal) :=
  let n := x.similarItemsClaimAllDonees
  x.reasonableCauseNoWillfulNeglect ||
   ((n ≤ 500 || x.cNotCloselyHeldOrPersonalService || x.describedOnReturn) &&
    (n ≤ 5000 || x.exemptFromAppraisal || x.obtainedAndReportedQualifiedAppraisal) &&
    (n ≤ 500000 || x.exemptFromAppraisal || x.attached))

theorem substantial_property (a : Appraisal) (amountLarge : a.similarItemsClaimAllDonees > 500000)
    (noExcuse : a.reasonableCauseNoWillfulNeglect = false) (nonexempt : a.exemptFromAppraisal = false) :
    requiredAppraisal a = true ↔
      (a.cNotCloselyHeldOrPersonalService = true ∨ a.describedOnReturn = true) ∧
      a.obtainedAndReportedQualifiedAppraisal = true ∧ a.attached = true := by
  simp [requiredAppraisal,noExcuse,nonexempt,and_assoc]; grind

/-- The $500, $5,000, $500,000 tests use the statutory aggregate
    across similar property. A return-wide Form 8283 filing test
    under the form instructions is additional. -/
def requires8283 (specialOrdinaryC : Bool) (totalNoncash : Nat) :=
  decide (totalNoncash > if specialOrdinaryC then 5000 else 500)

end TaxLaw.Charity
