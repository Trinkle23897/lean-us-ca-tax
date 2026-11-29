import TaxLaw.OpportunityFund
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)
open Markets (Entry categorized)

-- Direct cash investment under the legacy regime. An investor who
-- actually has an earlier election on the gain needs a separate ledger.
structure NewPlace where
  person : Personal.Input
  transaction : ZoneSale
  documentedCorporateQOFNoInterveningEvents : Bool
  deriving Repr, ToJson, FromJson
structure PlaceReport where
  postponed : Nat
  ordinaryCashInvestment : Nat
  includedFederally : Entry
  alreadyIncludedCA : Entry
  mandatoryBy : Option Date
  owner : Personal.Output
  deriving Repr, ToJson
def newPlace (n : NewPlace) : Except String PlaceReport := do
  let x := n.transaction
  if !n.documentedCorporateQOFNoInterveningEvents || !x.realized.valid2025 ||
    !x.invested.valid || x.invested.stamp < x.realized.stamp || x.invested.year > 2026 ||
    x.priorElectionOnGain then
    throw "Use a taxable capital gain reinvested directly in corporate QOF stock, no earlier election, special start dates, allocation rules, statutory relief or distribution. Verify recognition, designation, taxpayer eligibility and investor evidence."
  let d := deferred x
  let f := categorized x.longTermGain (x.netGain-d : Nat)
  let s := categorized x.longTermGain x.netGain
  return ⟨d,x.subscribed-d,f,s,if d > 0 then some (inclusionDate none) else none,
      ← Markets.passive n.person (Markets.dual f s)⟩
def newTract (octoberDay : Nat) : NewPlace :=
  ⟨Markets.pay 135000,⟨⟨2025,4,21⟩,⟨2025,10,octoberDay⟩,true,false,false,true,55000,75000,true⟩,true⟩

structure EarlyZone where
  person : Personal.Input
  original : ZoneSale
  exited : Date
  valueReceived : Nat
  fullCashSaleNoOtherBasisOrInclusions : Bool
  deriving Repr, ToJson, FromJson
structure ExitReport where
  heldYears : Nat
  inclusion : IncludedZone
  includedFederally : Entry
  stateProfitOnly : Entry
  owner : Personal.Output
  deriving Repr, ToJson
def exitPlace (q : EarlyZone) : Except String ExitReport := do
  let x := q.original
  if !q.fullCashSaleNoOtherBasisOrInclusions || !eligibleDeferral x ||
      !q.exited.valid2025 || x.invested.year ≥ 2025 || !Markets.possible x.invested q.exited ||
      x.subscribed == 0 || deferred x != x.subscribed then
    throw "Use an entire qualified corporate lot sold for cash in 2025. Verify earlier California inclusion, legacy deferral and no mixed investment, transfers, fees, distributions, other basis differences or NIIT exceptions."
  let yrs := Markets.completeYears x.invested q.exited
  let r := includeZone (deferred x) (uplift (deferred x) yrs) q.valueReceived true
  let long := Markets.laterYear x.invested q.exited
  let us := (categorized x.longTermGain r.originalGainNow).plus (categorized long r.subsequentProfit)
  let ca := categorized long ((q.valueReceived:Int)-x.subscribed)
  return ⟨yrs,r,us,ca,← Markets.passive q.person (Markets.dual us ca)⟩
def sellZone (years : Nat) (value := 125000) : EarlyZone :=
  let year := 2025-years
  ⟨Markets.pay 135000,⟨⟨year,4,21⟩,⟨year,6,6⟩,true,false,false,true,100000,100000,false⟩,
    ⟨2025,6,6⟩,value,true⟩
theorem holding_and_deadline :
    deferred (newTract 17).transaction = 55000 ∧ deferred (newTract 18).transaction = 0 ∧
    uplift 100000 7 = 15000 ∧ uplift 100000 6 = 10000 ∧
    (includeZone 100000 (uplift 100000 5) 80000 true).originalGainNow = 70000 :=
  by decide +kernel
end TaxLaw.Elections
