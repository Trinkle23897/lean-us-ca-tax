import TaxLaw.ProjectCreditTerms
import TaxLaw.RegularTaxUnder26
import TaxLaw.FamilyWorksheet
import TaxLaw.Return

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open TaxCode.Individual (Filing)
open PersonalCredit (Charges OtherCharge)

def personalCeilingRows (x : Charges) : CreditRows :=
  let ok := (MinimumLaw.regularAndCredit x).isSome
  let reg := x.chapterOneOtherThanExcluded
  let excluded := fun (entry : String × Option OtherCharge) =>
    let n := entry.2.map fun k => ((x.other.filter (·.1 == k)).map Prod.snd).sum
    [money true (n.getD x.additional55a),note true (entry.1 ++ " withheld from the regular-tax base")]
  let taxes := MinimumLaw.excludedCitations.map excluded
  [[money ok (PersonalCredit.ceiling x),requireReview (!ok) "Verify regular tax and allowed foreign credit"],
   [money ok (reg-x.credit27)],
   [money true x.additional55a],
   [note true "Part IV tax definitions"],
   [money true reg],
   [money true (x.additional55a+(x.other.map Prod.snd).sum),note true "Chapter 1 charges outside the regular-tax base"]] ++
   taxes.take 15 ++ [[note true "Former subparagraph P repealed"]] ++ taxes.drop 15 ++
   [[money true x.tentative55b1]]

/-- Form 1116 regular and AMT categories and foreign taxes after
    verifying source, deductions, limitations and §901 election. -/
structure ForeignPersonal where
  filing : Filing
  form2555 : Bool
  claim : Foreign.Credit
  regular : Nat
  tentativeBeforeCredit : Nat
  creditableTaxesAndFiguresVerified : Bool
  deriving Repr, ToJson, FromJson

def amount27 (q : ForeignPersonal) : Option (Nat × Nat) := do
  guard (q.creditableTaxesAndFiguresVerified && Foreign.creditable q.claim q.filing q.form2555)
  let (u,m) := Foreign.relief q.claim q.regular q.tentativeBeforeCredit
  return (min q.regular u,min q.tentativeBeforeCredit m)

def smallForeignTax (filing : Filing) (n : Nat) : ForeignPersonal :=
  ⟨filing,false,.election904j true true n,1200,820,true⟩
def limitWithForeign : Charges := ⟨3200,300,200,3300,[(.distribution72,200),(.hsa223,800)]⟩

theorem reporting_election_limit :
    amount27 (smallForeignTax .single 300) = some (300,300) ∧
    amount27 (smallForeignTax .single 301) = none ∧
    amount27 (smallForeignTax .mfj 600) = some (600,600) ∧
    amount27 (smallForeignTax .mfj 601) = none ∧
    MinimumLaw.regularAndCredit limitWithForeign = some (3200,3300,3300) := by decide +kernel

/-- Lines actually used, including the refundable part of AOTC in
    americanOpportunity. Each signed balance equals amount due less
    refund after the deposits on the return. -/
structure FamilyClaimAccount where
  usAGI : Int
  caAGI : Int
  usTaxable : Int
  caTaxable : Int
  itemizing : Bool
  regularIncludingPremiumRepayment : Nat
  amt : Nat
  foreignCredit : Nat
  limit26 : Nat
  child : Int
  others : Int
  additionalChild : Int
  readings : Personal.RefundComparison
  workCredit : Int
  dependentCare : Int
  americanOpportunity : Int
  lifetimeLearning : Int
  minimumUsed : Int
  minimumCarry : Int
  caWorkCredit : Int
  caYoungChild : Int
  federalNetTax : Int
  stateNetTax : Int
  combinedNetTax : Int
  balanceDueLessRefund : Option (Int × Int)
  deriving Repr, DecidableEq, ToJson

def personalClaimAccount (x : Personal.Output) (p : Option Payments.Both) : Option FamilyClaimAccount := do
  let l := x.federal.line
  let a := x.federal.audit
  let ca := x.california
  let reg := (l.regularTax+a.health.repayment).toNat
  let ftc := a.regularFTC.toNat
  let (_,cap,_) ← MinimumLaw.regularAndCredit ⟨reg,l.amt.toNat,ftc,a.netTentative.toNat,[]⟩
  guard (l.nonrefundableCredits-ftc-a.minimumCredit ≤ cap)
  let balance := fun (v : Payments.Settlement) => (v.balanceDueDollars:Int)-v.refundDollars
  let due := p.map fun v => (balance v.federal,balance v.california)
  return ⟨l.agi,ca.worldAGI,l.taxableIncome,ca.source.taxable,a.itemizing,reg,l.amt.toNat,ftc,cap,
    l.ctc,l.odc,l.actc,a.actcComparison,l.eitc,l.cdcc,l.aotc,l.llc,a.minimumCredit,a.minimumCarry,
    ca.refundable.eitc,ca.refundable.young,l.netTax,ca.netTax,x.netTax,due⟩

def filingWithLimits (x : TaxLaw.Return) : Option FamilyClaimAccount := do
  let r ← (TaxLaw.file x).toOption
  personalClaimAccount r.owner r.settlement

def filingLimitsRule (k : String) (x : TaxLaw.Return) : Option (Resolution FamilyClaimAccount) := do
  guard (["US:24","US:26","US:27"].contains k)
  let account ← filingWithLimits x
  return .onlyWhen true account account

theorem filingLimits_exact (k : String) (x : TaxLaw.Return) (a : FamilyClaimAccount) :
    resolve (filingLimitsRule k) x = some a ↔ permits (filingLimitsRule k) x a :=
  prescribed_effect _ _ _

def familyPayments (us ca : Nat) : Payments.Prepaid :=
  let deposit := fun n => Payments.Deposits.mk none n ⟨0,0,0,0⟩ 0
  ⟨deposit us,deposit ca,0⟩
def firstParentReturn : TaxLaw.Return :=
  {income := FilingCredit.exampleWith (FilingCredit.filing FilingCredit.workId),
   payments := some (familyPayments 700 100)}
def foreignParentReturn (tax : Nat) : TaxLaw.Return :=
  let x := FilingCredit.exampleWith (FilingCredit.filing FilingCredit.workId) .employmentSSN false 70000
  let h := {x.base.household with ordinaryDividends := 1500}
  let ca := {x.base.california with claims := {}}
  {income := {x with
     base := {x.base with household := h, california := ca},
     foreignCredit := .election904j true true tax},
   payments := some (familyPayments 5000 1000)}

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem refundable_child_enters_settlement :
    (filingWithLimits firstParentReturn).map
      (fun x => (x.child,x.additionalChild,x.workCredit,x.balanceDueLessRefund.map Prod.fst)) =
      some (0,1125,3409,some (-5234)) := by decide +kernel

theorem foreign_tax_before_personal_credits :
    let account := filingWithLimits (foreignParentReturn 300)
    let untaxed := filingWithLimits (foreignParentReturn 0)
    account.map (fun r => (r.foreignCredit,r.child)) = some (300,2200) ∧
    account.map (fun r => (r.limit26+300,r.combinedNetTax+300)) =
      untaxed.map (fun r => (r.limit26,r.combinedNetTax)) ∧
    filingWithLimits (foreignParentReturn 301) = none := by decide +kernel

end TaxLaw.BusinessCreditsLaw
