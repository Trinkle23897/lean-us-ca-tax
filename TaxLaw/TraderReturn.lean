import TaxLaw.ContractMarket

namespace TaxLaw.Markets
open SourceReading Lean
open California (Date)

structure Short where
  day : Date
  closing : Date
  deliveredAcquired : Date
  samePropertyAlreadyLongAtStart : Bool
  samePropertyNewWithinYearOrByClosing : Bool
  netProceeds : Nat
  deliveryCost : Nat
  deriving Repr, ToJson, FromJson

def shortGain (t : Short) : Int := (t.netProceeds:Int)-t.deliveryCost
def treatedLong (t : Short) :=
  if shortGain t > 0 && t.samePropertyNewWithinYearOrByClosing then false
  else if shortGain t < 0 && t.samePropertyAlreadyLongAtStart then true
  else laterYear t.deliveredAcquired t.closing
def soldShort (t : Short) : Entry := categorized (treatedLong t) (shortGain t)
def shortSales : Article "US:1233" :=
  ⟨direct (fun x => possible x.day x.closing && possible x.deliveredAcquired x.closing) soldShort⟩

-- Acquisition order, limited to short quantity. Caller identifies the
-- affected substantially identical property. Return newly started quantity.
def resetLots : Nat → List Nat → List Nat
  | _,[] => []
  | n,a::xs => min n a :: resetLots (n-a) xs
theorem reset_quantity (n : Nat) (xs : List Nat) :
    (resetLots n xs).sum = min n xs.sum := by
  induction xs generalizing n with
  | nil => simp [resetLots]
  | cons a rest ih => simp only [resetLots,List.sum_cons,ih]; omega

def resetDate (endShort earlierDisposal : Date) :=
  if earlierDisposal.stamp ≤ endShort.stamp then earlierDisposal else endShort
def pairedPut (acquiredTogetherAfterAug1954 identified exercised deliveredNamedOnly : Bool) (premium : Nat) :=
  let exempt := acquiredTogetherAfterAug1954 && identified && (!exercised || deliveredNamedOnly)
  (exempt,if exempt && !exercised then premium else 0)
theorem short_loss_overrides (x : Short) (h : x.samePropertyAlreadyLongAtStart) (loss : shortGain x < 0) :
    (soldShort x).capital.long = shortGain x := by
  simp [soldShort,treatedLong,h,loss,categorized]; grind

structure TradingYear where
  inputExcludingTrades : Personal.Input
  capital1256 : List Contract
  expiredOrClosedSecurityOptions : List OptionExit
  closedCapitalShorts : List Short
  verifiedPassiveIdenticalBasesNoHedgesDeferralsDealerOrOtherOverrides : Bool
  deriving Repr, ToJson, FromJson
structure Trades where
  net1256 : Int
  on6781 : Entry
  totalIncome : Entry
  owner : Personal.Output
  deriving Repr, ToJson

def combined (items : List Entry) := items.foldr Entry.plus {}
theorem year_matches (items : List Entry) :
    (combined items).net = (items.map Entry.net).sum := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    change (Entry.plus x (combined xs)).net = x.net+(xs.map Entry.net).sum
    simp only [Entry.net,Entry.plus] at *; omega

def settle (t : TradingYear) : Except String Trades := do
  if !t.verifiedPassiveIdenticalBasesNoHedgesDeferralsDealerOrOtherOverrides ||
      !t.capital1256.all (fun x => mark x && !x.otherwiseOrdinary && !x.limitedPartnerOrEntrepreneur &&
        !dealerPosition x.kind && !x.syndicate && !x.bonaFideIdentifiedHedge) ||
      !t.expiredOrClosedSecurityOptions.all (fun o => o.underlyingCapital && !o.excludedFrom1234 &&
          o.terminated.valid2025 && possible o.opened o.terminated && (!o.lapsed || o.closingAmount == 0)) ||
      !t.closedCapitalShorts.all (fun s => s.closing.valid2025 && possible s.day s.closing &&
        possible s.deliveredAcquired s.closing) then
    throw "Use eligible investment contracts at last business day or actual close and ordinary unexercised investment options. Verify §988, straddles, §1259, wash sales, substitutes and carrybacks separately."
  let contracts := (t.capital1256.map increment).sum
  let c := fortySixty contracts
  let all := combined (c::t.expiredOrClosedSecurityOptions.map exit ++ t.closedCapitalShorts.map soldShort)
  let y ← passive t.inputExcludingTrades (dual all all)
  return ⟨contracts,c,all,y⟩
def crude (now prior : Int) : Contract :=
  ⟨.regulatedFuture true true,false,false,false,false,false,now,prior⟩
def futures (profit : Int) : TradingYear :=
  ⟨pay 204000,[crude profit 7000],[],[],true⟩
def optionsYear (seller : Bool) : TradingYear :=
  ⟨pay 204000,[],[⟨seller,true,false,if seller then 30000 else 10000,
    ⟨2023,9,1⟩,⟨2025,2,4⟩,if seller then 10000 else 30000,false⟩],[],true⟩
def soldLoss (hadLong : Bool) : TradingYear :=
  let t := optionsYear true
  {t with closedCapitalShorts := [⟨⟨2024,7,5⟩,⟨2025,2,3⟩,⟨2025,2,3⟩,hadLong,true,7000,9000⟩]}
theorem published_future :
    (marked (crude 6000 7000)).capital = ⟨-400,-600⟩ ∧
    (marked (crude 7000 0)).capital = ⟨2800,4200⟩ := by decide +kernel
end TaxLaw.Markets
