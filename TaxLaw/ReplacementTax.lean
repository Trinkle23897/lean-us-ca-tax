import TaxLaw.ControlBasis
import TaxLaw.CorporateReturn
namespace TaxLaw.Rebuilding
open Lean
open Disposition
-- 2025 cash taking of bare California business land. Stock is purchased
-- for cash in one block; target assets are measured immediately at control.
structure Land where
  firmExcludingEvent : CorpContact.Filing
  allHereBareRealtyHeldForUseNotSaleNoRecaptureNoGroupReturn : Bool
  onlyPurchaseNoOtherStockEqualInitialBasesAndNoCurrentBasisDependentItems : Bool
  sameProceedsAndValidSeparateElectionsExtensionsAndReturnAdjustments : Bool
  taken : Date
  firstThreat : Option Date
  bought : Date
  gross : Nat
  oldAdjustedBasis : Nat
  cost1012 : Nat
  purchasedToReplaceAndHeldAtTakingIfEarlier : Bool
  similarServiceUse : Bool
  likeKindBusinessOrInvestment : Bool
  stock : Option Target
  sellerRelated267Or707 : Bool
  sellerAcquiredFromUnrelated : Option Date
  usElected : Bool
  caElected : Bool
  latestApprovedIRS : Option Date
  latestApprovedFTB : Option Date
  deriving FromJson, ToJson, Repr

def allowedLand (s : Land) :=
  s.allHereBareRealtyHeldForUseNotSaleNoRecaptureNoGroupReturn &&
  (match s.firmExcludingEvent.company.state.apportionment with | .allHere => true | _ => false) &&
  s.firmExcludingEvent.company.state.activities.daysInYear == 365 &&
  s.onlyPurchaseNoOtherStockEqualInitialBasesAndNoCurrentBasisDependentItems &&
  s.sameProceedsAndValidSeparateElectionsExtensionsAndReturnAdjustments &&
  s.taken.valid2025 && s.bought.valid && s.cost1012 > 0 && s.gross ≥ s.oldAdjustedBasis &&
  s.firstThreat.all (fun d => d.valid && d.stamp ≤ s.taken.stamp) &&
  s.latestApprovedIRS.all (fun d => d.valid) && s.latestApprovedFTB.all (fun d => d.valid) &&
  s.sellerAcquiredFromUnrelated.all (fun d => d.valid && s.sellerRelated267Or707 && d.stamp ≤ s.bought.stamp) &&
  s.stock.all (fun t => 0 < t.votesTotal && t.votes ≤ t.votesTotal &&
    t.nonvotingShares ≤ t.singleNonvotingClassTotal && s.similarServiceUse == !t.similarAtControl.isEmpty)

def takingLand (ca : Bool) (s : Land) : Conversion :=
  ⟨.seizedOrRequisitionOrCondemnationIncludingThreat,s.taken,s.firstThreat,⟨2025,12,31⟩,
   if ca then s.latestApprovedFTB else s.latestApprovedIRS,false,false,true⟩

def vehicle (s : Land) : Bought :=
  ⟨s.bought,s.cost1012,s.purchasedToReplaceAndHeldAtTakingIfEarlier,true,s.similarServiceUse,
   s.stock.isSome,s.stock.elim 0 (fun t => ppm t.votes t.votesTotal),
   s.stock.elim 0 (fun t => ppm t.nonvotingShares t.singleNonvotingClassTotal),
   s.likeKindBusinessOrInvestment,false,none,false,⟨true,0,s.gross-s.oldAdjustedBasis,s.sellerRelated267Or707,false⟩⟩

def interval (ca : Bool) (s : Land) := conversionWindow ca (boughtUnder (takingLand ca s) (vehicle s))

def payment (ca : Bool) (s : Land) : MoneyEvent :=
  let w := interval ca s
  let b := vehicle s
  let other := s.sellerAcquiredFromUnrelated.any (fun d => w.1 ≤ d.stamp && d.stamp ≤ w.2)
  ⟨takingLand ca s,s.gross,s.gross-s.oldAdjustedBasis,if ca then s.caElected else s.usElected,
    [{b with parties := {b.parties with portionBoughtFromUnrelatedDuringPeriod := other}}]⟩

def liability (ca : Bool) (s : Land) := moneyTerms ca (payment ca s)

theorem cash_return (s : Land) :
    caConversion (.money (payment true s)) = .money (liability true s) ∧
    conversionAnswer false (.money (payment false s)) = .money (liability false s) ∧
    (∀ ca, (liability ca s).deferred+(liability ca s).recognized = s.gross-s.oldAdjustedBasis) := by
  refine ⟨rfl,rfl,?_⟩
  intro ca
  have a := (conversion_balance ca (payment ca s) (Nat.sub_le _ _)).1
  rw [Nat.add_comm]
  exact a

theorem votes_control (s : Land) (t : Target) (h : s.stock = some t) :
    control80 (vehicle s) ↔
     5*t.votes ≥ 4*t.votesTotal ∧ 5*t.nonvotingShares ≥ 4*t.singleNonvotingClassTotal := by
  simp [control80,vehicle,h,includes_exactly_four_fifths]

def enterLand (s : Land) : CorpContact.Filing :=
  let f := s.firmExcludingEvent
  {f with company := {f.company with
    federalAdjustment := f.company.federalAdjustment + (liability false s).recognized,
    stateAdjustmentBeforeSourcing := f.company.stateAdjustmentBeforeSourcing + (liability true s).recognized}}

structure LandTax where
  federalPeriod : Nat × Nat
  californiaPeriod : Nat × Nat
  federalConversion : ReplacementResult
  californiaConversion : ReplacementResult
  federalBasis : Nat
  federalTargetReductions : Option Reductions
  californiaBasis : Option Nat
  review24947BeforeUsingCABasis : Bool
  corporation : CorpContact.Result
  deriving Repr, ToJson

def assessmentLand (s : Land) (r : CorpContact.Result) : LandTax :=
  let a := liability false s
  let b := liability true s
  let f := s.cost1012-a.deferred
  ⟨interval false s,interval true s,a,b,f,s.stock.map (fun t => reduces t a.deferred f),
   if b.deferred == 0 then some s.cost1012 else none,b.deferred != 0,r⟩

def fileLand (s : Land) : Except String LandTax := do
  if !allowedLand s then
    throw "Verify land, dates, share classes, target use, initial basis, election and independent current returns. No California basis use pending §24947 review."
  return assessmentLand s (← CorpContact.file (enterLand s))

theorem corporate_tax (s : Land) (r : LandTax) (h : fileLand s = .ok r) :
    let c := s.firmExcludingEvent.company
    let f := r.corporation
    allowedLand s ∧
    f.us.beforeLoss + f.stateDeductionUS = c.operatingProfit + c.federalAdjustment +
      c.nonbusinessHere + c.nonbusinessElsewhere + r.federalConversion.recognized ∧
    (enterLand s).company.stateAdjustmentBeforeSourcing = c.stateAdjustmentBeforeSourcing +
      r.californiaConversion.recognized ∧
    f.combined = f.ca.tax+f.us.netTax ∧
    (r.californiaConversion.deferred > 0 →
      r.californiaBasis = none ∧ r.review24947BeforeUsingCABasis ∧
        postEvent true (.purchased [s.cost1012] r.californiaConversion.deferred false) = .review24947c) := by
  unfold fileLand at h
  split at h <;> try contradiction
  cases k : CorpContact.file (enterLand s) <;> simp only [k,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i b
  have tax := (CorpContact.received _ _ k).2.2.2
  have eq := Except.ok.inj h
  rw [←eq]
  simp only [assessmentLand,enterLand] at tax ⊢
  simp [postEvent]; grind
end TaxLaw.Rebuilding
