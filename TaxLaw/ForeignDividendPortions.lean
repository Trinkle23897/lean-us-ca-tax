import TaxLaw.DividendFinancing

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

structure Upstream where
  directOrViaWhollyOwnedForeign : Bool
  stake : DRD.Stake
  regulatedFundOrRealtyTrust : Bool
  domesticEP : Nat
  deriving Repr, FromJson, ToJson
def countedUpstream (foreignPortion : Bool) (u : Upstream) :=
  u.directOrViaWhollyOwnedForeign && DRD.held u.stake 8000 &&
    (foreignPortion || !u.regulatedFundOrRealtyTrust)

-- Allocate prior distributions and deficits before supplying the
-- remaining nonnegative §964/§986 pools. The current-year amount is
-- measured at the foreign year-end before current-year distributions.
structure EarningsPool where
  starts : Date
  total : Nat
  taxableECI : Nat
  domesticDividends : List Upstream
  whollyOwnedThroughout : Bool
  allGrossEffectivelyConnected : Bool
  legacy1562 : Bool
  deriving Repr, FromJson, ToJson
def upstreamEP (foreignPortion : Bool) (y : EarningsPool) :=
  ((y.domesticDividends.filter (countedUpstream foreignPortion)).map Upstream.domesticEP).sum
def domesticEP (f : Bool) (y : EarningsPool) := y.taxableECI + upstreamEP f y
def totalPools (ys : List EarningsPool) := (ys.map EarningsPool.total).sum
def validPool (y : EarningsPool) :=
  y.starts.valid && y.domesticDividends.all (fun u => DRD.validStake u.stake) &&
    y.taxableECI+(y.domesticDividends.map Upstream.domesticEP).sum ≤ y.total

inductive ForeignTradeIncome where
  | noFSC | exemptTrade | nonexempt923a2 | exemptOnlyBy923a4 | taxableOtherECI | other
  deriving Repr, FromJson, ToJson, DecidableEq

-- Split a mixed distribution into tranches by E&P source. Hybrid
-- accounts, extraordinary reductions and treaty choices refer to this
-- tranche. Tiered receipts use the tested shareholder's hypothetical
-- direct deduction under Reg. §1.245A(e)-1(c).
structure DistributionAbroad where
  domesticRecipient : Bool
  ownership245a : DRD.Stake
  attributed951b : DRD.Stake
  pfic : Bool
  cfc : Bool
  currentForeignYearEnds : Date
  firstQualifyingYear : Date
  pools : List EarningsPool
  paidFrom : EarningsPool
  ownsAllThroughReceiptYear : Bool := false
  legacy1562AtReceipt : Bool := false
  fsc : ForeignTradeIncome := .noFSC
  foreignUnderTreaty : Bool := false
  treatyBenefitsChosen : Bool := false
  sale1248 : Bool := false
  deemed1291d2B : Bool := false
  screen : Screening
  hybridAccountsAllocated : Nat := 0
  otherwiseBarredByRegulation : Nat := 0
  recipientAlsoCFCOfUSCorporateOwner : Bool := false
  ownerShare951a2BP : Nat := 0
  epStatusAccountsAndAllocationsVerified : Bool
  deriving Repr, FromJson, ToJson

def allECI (x : DistributionAbroad) (y : EarningsPool) :=
  x.domesticRecipient && x.ownsAllThroughReceiptYear && y.whollyOwnedThroughout &&
    y.allGrossEffectivelyConnected && !y.legacy1562 && !x.legacy1562AtReceipt
def post1986 (x : DistributionAbroad) :=
  x.pools.filter (fun y => y.starts.stamp > 19861231 &&
    y.starts.stamp ≥ x.firstQualifyingYear.stamp && !allECI x y)
def us245EP (x : DistributionAbroad) := ((post1986 x).map (domesticEP false)).sum
def outsideEP (x : DistributionAbroad) := totalPools x.pools - (x.pools.map (domesticEP true)).sum
def qualified245 (x : DistributionAbroad) := !x.pfic && DRD.held x.ownership245a 1000
def qualifyingOwner (x : DistributionAbroad) :=
  x.attributed951b.voteBP ≥ 1000 || x.attributed951b.valueBP ≥ 1000
def specified245A (x : DistributionAbroad) :=
  qualifyingOwner x && (!x.pfic || x.cfc) &&
    (x.domesticRecipient || x.recipientAlsoCFCOfUSCorporateOwner)
def validDistribution (x : DistributionAbroad) :=
  x.epStatusAccountsAndAllocationsVerified && x.currentForeignYearEnds.valid && x.firstQualifyingYear.valid &&
  DRD.validStake x.ownership245a && DRD.validStake x.attributed951b &&
  x.pools.all (fun y => validPool y && y.starts.stamp ≤ x.currentForeignYearEnds.stamp) &&
  validPool x.paidFrom && x.paidFrom.starts.stamp ≤ x.currentForeignYearEnds.stamp &&
  (!x.ownsAllThroughReceiptYear || DRD.held x.ownership245a 10000) &&
  x.ownerShare951a2BP ≤ 10000 && !(x.domesticRecipient && x.recipientAlsoCFCOfUSCorporateOwner) &&
  x.screen.fhlb.isNone && screenValid {x.screen with part := .us245}
def otherwiseUS (x : DistributionAbroad) :=
  x.fsc == .noFSC && !allECI x x.paidFrom && qualified245 x && !x.sale1248
def separateTreaty (x : DistributionAbroad) :=
  otherwiseUS x && us245EP x > 0 && x.screen.grossDividend > 0 &&
  x.foreignUnderTreaty && x.treatyBenefitsChosen
def valid245 (x : DistributionAbroad) :=
  validDistribution x && (!otherwiseUS x ||
    (totalPools (post1986 x) > 0 && x.firstQualifyingYear.stamp ≤ x.currentForeignYearEnds.stamp))
def domesticPart (x : DistributionAbroad) :=
  remainingDividend {x.screen with part := .us245}
def nominal245 (x : DistributionAbroad) :=
  let n := domesticPart x
  match x.fsc with
  | .exemptTrade => if x.domesticRecipient then n else 0
  | .taxableOtherECI => if x.domesticRecipient then DRD.ratio (DRD.basicRate x.ownership245a) 100 n else 0
  | .noFSC =>
    DRD.usShare ⟨otherwiseUS x && !separateTreaty x,us245EP x,totalPools (post1986 x),
                  n,x.ownership245a,allECI x x.paidFrom,true⟩
  | _ => 0

def preliminary245A (x : DistributionAbroad) :=
  let h := holdingWithRisk x.screen.period true
  DRD.foreignShare ⟨specified245A x && !x.deemed1291d2B,x.pfic,x.cfc,false,h,
    remainingDividend {x.screen with part := .foreign245A},outsideEP x,totalPools x.pools⟩
def hybridAmount (x : DistributionAbroad) :=
  if x.cfc then min (preliminary245A x) x.hybridAccountsAllocated else 0
def nominal245A (x : DistributionAbroad) :=
  if x.domesticRecipient then preliminary245A x - hybridAmount x - x.otherwiseBarredByRegulation else 0
def tieredShare (x : DistributionAbroad) :=
  if x.recipientAlsoCFCOfUSCorporateOwner then DRD.ratio x.ownerShare951a2BP 10000 (hybridAmount x) else 0
def valid245A (x : DistributionAbroad) :=
  validDistribution x && (!specified245A x || totalPools x.pools > 0) &&
    x.otherwiseBarredByRegulation ≤ preliminary245A x - hybridAmount x

theorem hybrid_account_ceiling (x : DistributionAbroad) :
    hybridAmount x ≤ x.hybridAccountsAllocated ∧
    nominal245A x + hybridAmount x ≤ preliminary245A x := by
  unfold nominal245A hybridAmount
  split <;> split <;> omega
theorem domestic_shareholder_distinction (x : DistributionAbroad)
    (vote : x.ownership245a.voteBP < 1000) (value : x.attributed951b.valueBP ≥ 1000) :
    qualified245 x = false ∧ qualifyingOwner x := by
  simp [qualified245,DRD.held,qualifyingOwner,Nat.not_le.mpr vote,value]

def internationalCompany : DistributionAbroad :=
  let y : EarningsPool :=
    ⟨⟨2025,1,1⟩,1000,300,[⟨true,⟨8000,8000⟩,true,100⟩],false,false,false⟩
  let period : DividendWindow := {acquired := ⟨2024,1,1⟩, exDay := ⟨2025,1,1⟩, through := ⟨2025,1,1⟩}
  {domesticRecipient := true, ownership245a := ⟨2000,2000⟩, attributed951b := ⟨2000,2000⟩,
   pfic := false, cfc := true, currentForeignYearEnds := ⟨2025,12,31⟩, firstQualifyingYear := y.starts,
   pools := [y], paidFrom := y, hybridAccountsAllocated := 50,
   screen := {part := .us245, grossDividend := 1000, period, limits := {income := 5000}},
   epStatusAccountsAndAllocationsVerified := true}
set_option maxRecDepth 24000 in
theorem different_source_pools :
    let x := internationalCompany
    let tier := {x with domesticRecipient := false, recipientAlsoCFCOfUSCorporateOwner := true,
                        ownerShare951a2BP := 4000}
    valid245 x ∧ valid245A x ∧ nominal245 x = 195 ∧ nominal245A x = 550 ∧
    nominal245A tier = 0 ∧ tieredShare tier = 20 ∧
    nominal245 {x with foreignUnderTreaty := true, treatyBenefitsChosen := true} = 0 ∧
    nominal245A {x with screen := {x.screen with period := {x.screen.period with acquired := ⟨2024,1,2⟩}}} = 0 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
