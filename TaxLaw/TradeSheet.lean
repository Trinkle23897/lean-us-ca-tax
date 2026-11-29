import TaxLaw.TradePriority
namespace TaxLaw.TradeParts
open Lean
open TaxCode.Individual

-- 2025 non-SSTB. All QBI and its capital/wages are from one
-- qualified activity. REIT and non-SSTB PTP items are qualified and
-- reported. No other current/carry losses, aggregation, or co-op.
structure Case where
  filing : Filing
  taxableBeforeDeduction : Nat
  netCapitalWithQualifiedDividends : Nat
  tradeIncome : Int
  payroll : List PayrollLine
  assets : List QBI.Asset
  exchange? : Option Replacement
  reportedToHolder : Report
  interest : Interest
  eligibleREIT : Nat
  qualifiedPTP : Int
  eligible743adjustments : List (Int × Int)
  termsAssetDeferralAndUniqueAmountsReviewed : Bool
  deriving Repr, FromJson, ToJson

def properties (c : Case) :=
  c.assets ++ (c.exchange?.map slices).getD []
def produced (c : Case) : Lines :=
  ⟨c.tradeIncome,(c.payroll.map (accepted year2025)).sum,((properties c).map QBI.capital).sum,
    c.eligibleREIT,c.qualifiedPTP⟩
def matchesPartner (c : Case) := match c.interest with
  | .partnership _ _ _ => true
  | _ => c.eligible743adjustments.isEmpty

def agreed (c : Case) :=
  valid c.interest && matchesPartner c && c.termsAssetDeferralAndUniqueAmountsReviewed &&
    c.payroll.all (fun x => x.paidDeferredOrContributed.valid) &&
    (properties c).all (fun a => a.placed.valid && a.daysUsed ≤ 365 && a.placed.year ≤ 2025) &&
    c.exchange?.all (fun x => x.oldPlaced.stamp ≤ x.asset.placed.stamp &&
      x.asset.unadjustedBasis == deferredUBIA x)

structure Sheet where
  eligibleEntityItems : Lines
  retainedOrOtherOwners : Lines
  transmitted : Lines
  ownerEffective : Lines
  carryBusiness : Nat
  carryPortfolio : Nat
  ownComponent : Nat
  portfolioComponent : Nat
  limit : Nat
  deductionAtHolder : Nat
  deriving Repr, ToJson, DecidableEq

def owner (c : Case) :=
  let pre := allocate c.interest (produced c)
  k1 c.reportedToHolder {pre with ubia := partnerCapital pre.ubia c.eligible743adjustments}

def applyAtHolder (c : Case) : Sheet :=
  let all := produced c
  let pre := allocate c.interest all
  let h := owner c
  let net := (h.reit:Int)+h.ptp
  let pub := QBI.fifth net.toNat
  let trade := QBI.column c.filing c.taxableBeforeDeduction ⟨[],h.qbi,h.wage,h.ubia,0⟩ 0
  let limit := QBI.fifth (c.taxableBeforeDeduction-c.netCapitalWithQualifiedDividends)
  ⟨all,rest all pre,pre,h,(-h.qbi).toNat,(-net).toNat,trade.eligible,pub,limit,min (trade.eligible+pub) limit⟩

def deduction (c : Case) : Except String Sheet :=
  if agreed c then .ok (applyAtHolder c)
  else .error "Review entity and recipient, unique qualified items, special methods, dates, ownership fractions, replacement UBIA and excess §743(b) adjustments."

theorem holder_caps (c : Case) (d : Sheet) (h : deduction c = .ok d) :
    d.eligibleEntityItems.qbi = d.transmitted.qbi+d.retainedOrOtherOwners.qbi ∧
    d.deductionAtHolder ≤ QBI.fifth (c.taxableBeforeDeduction-c.netCapitalWithQualifiedDividends) ∧
    (d.carryBusiness > 0 → d.deductionAtHolder ≤ d.portfolioComponent) ∧
    (d.carryPortfolio > 0 → d.deductionAtHolder ≤ d.ownComponent) := by
  have e : d = applyAtHolder c := by unfold deduction at h; grind
  subst d
  have v := all_items c.interest (produced c)
  let q := owner c
  let x : QBI.Totals := ⟨[],q.qbi,q.wage,q.ubia,0⟩
  have l := QBI.lost_wages c.filing c.taxableBeforeDeduction 0 x
  change q.qbi.toNat ≤ 0 → _ at l
  simp only [applyAtHolder,QBI.fifth]
  unfold x q at l
  grind
end TaxLaw.TradeParts
