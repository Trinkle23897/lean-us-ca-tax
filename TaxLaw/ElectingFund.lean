import TaxLaw.ForeignFunds
namespace TaxLaw.Markets
open SourceReading Lean

structure ElectionQ where
  pficThisYear : Bool
  byExtendedDueDateOrLateRelief : Bool
  continuingElection : Bool
  validRevocation : Bool
  companyInformation : Bool
  deriving Repr, ToJson, FromJson
def electedQ (q : ElectionQ) := q.companyInformation && !q.validRevocation &&
  (q.byExtendedDueDateOrLateRelief || q.continuingElection)
def choiceQ : Article "US:1295" :=
  ⟨direct ElectionQ.pficThisYear electedQ⟩

-- Attributable dollar amounts under an established pro rata allocation.
-- Same taxpayer. Distribution including loans proved out of taxed E&P.
structure EarningsQ where
  openingUS : Nat
  openingCA : Nat
  attributableEP : Nat
  attributableNetCapital : Nat
  provenPTDistribution : Nat
  treatedLoan : Nat
  deriving Repr, ToJson, FromJson
def netQ (p : EarningsQ) : Entry :=
  let g := min p.attributableEP p.attributableNetCapital
  {ordinary := ↑(p.attributableEP-g),capital := ⟨0,g⟩}
def ptQ (p : EarningsQ) := p.provenPTDistribution+p.treatedLoan
def closingQ (p : EarningsQ) := p.openingUS+p.attributableEP-ptQ p
def currentQ : Article "US:1293" :=
  ⟨direct (fun x : ElectionQ × EarningsQ =>
     x.1.pficThisYear && electedQ x.1 && ptQ x.2 ≤ x.2.openingUS+x.2.attributableEP)
    (fun x => (netQ x.2,closingQ x.2,ptQ x.2))⟩
theorem income_basis (p : EarningsQ) (h : ptQ p ≤ p.openingUS+p.attributableEP) :
    (netQ p).net = (p.attributableEP:Int) ∧
     closingQ p+ptQ p = p.openingUS+p.attributableEP := by
  simp only [netQ,Entry.net,closingQ]; omega

structure ExtendQ where
  electedByDueDateIncludingExtensions : Bool
  included951 : Bool
  chapterOne : Nat
  recomputedWithoutUndistributed : Nat
def deferQ (q : ExtendQ) :=
  if q.electedByDueDateIncludingExtensions && !q.included951
    then q.chapterOne-q.recomputedWithoutUndistributed else 0
inductive ExpiresQ where
  | immediately | unextendedReturn (amount : Nat) | continuing
def endExtension (unpaid attributedToNewestPT : Nat) (transferOrCessation jeopardy : Bool) :=
  if jeopardy then ExpiresQ.immediately
  else if transferOrCessation then .unextendedReturn unpaid
  else if attributedToNewestPT > 0 then .unextendedReturn (min unpaid attributedToNewestPT)
  else .continuing
def paymentTime : Article "US:1294" :=
  ⟨direct (fun x : ExtendQ => x.electedByDueDateIncludingExtensions && !x.included951)
    (fun x => (deferQ x,decide (deferQ x > 0)))⟩
theorem one_tax (q : ExtendQ) : deferQ q ≤ q.chapterOne ∧ (q.included951 → deferQ q = 0) := by
  unfold deferQ; grind

structure FundInvestor where
  person : Personal.Input
  classification : FundHistory
  choice : ElectionQ
  profit : EarningsQ
  election1411 : Bool
  timelyDefer : Bool
  cleanPedigreeNoCFCOrSaleAndPTOnlyCADividend : Bool
  deriving Repr, ToJson, FromJson
structure QReport where
  inclusions : Four Entry
  basisUS : Nat
  basisCA : Nat
  changeTo8960MAGI : Int
  extensionBeforeInterest : Nat
  netAfterExtension : Int
  owner : Personal.Output
  deriving Repr, ToJson

def annualQ (i : FundInvestor) : Except String QReport := do
  let b := i.profit
  if !i.cleanPedigreeNoCFCOrSaleAndPTOnlyCADividend || i.classification.current.controlled ||
    fundNow i.classification != some true || !i.choice.pficThisYear || !electedQ i.choice ||
    b.treatedLoan != 0 || (i.timelyDefer && ptQ b > 0) ||
    i.classification.holderOrPredecessorTaint || ptQ b > b.openingUS+b.attributableEP then
    throw "Require verified QEF from first year, PFIC statement, matching AMT, no transfers, loans, §951, FTC, prior deferrals or non-dividend state distributions. For §1294 use fully undistributed earnings."
  let u := netQ b
  let a := if i.election1411 then 0 else (ptQ b:Int)-b.attributableEP
  let h := i.person.base.household
  if (!i.election1411 && (h.shortTermGains < 0 || h.longTermGains < 0 || i.person.prior2024?.isSome)) then
    throw "Recompute special NIIT loss offsets separately."
  let e := dual u ({ordinary := b.provenPTDistribution} : Entry)
  let t ← withBooks i.person e (u.ordinary+a) a
  let without ← Personal.calculate i.person
  let owed := deferQ ⟨i.timelyDefer,false,t.federal.line.incomeTaxAfterCredits.toNat,
                         without.federal.line.incomeTaxAfterCredits.toNat⟩
  if i.timelyDefer && t.federal.line.refundableCredits != without.federal.line.refundableCredits then
    throw "Determine the effect of changed refundable credits on the payment extension."
  return ⟨e,closingQ b,b.openingCA,a,owed,t.netTax-owed,t⟩
def electedFund (niit extension : Bool) (distribution := 0) : FundInvestor :=
  ⟨pay 192000,ordinaryTest 75 48,⟨true,true,false,false,true⟩,
   ⟨100000,100000,24000,6000,distribution,0⟩,niit,extension,true⟩
end TaxLaw.Markets
