import TaxLaw.ParcelFlow

namespace TaxLaw.Replacement
open SourceReading California Lean

-- Mobilehome parks and floating home marinas. The marina must
-- satisfy Civil Code §800.4. Units are basis points (parts/10000);
-- computations at the threshold require exact inputs in this unit.
structure Buy where
  day : Date
  asOf : Date
  tenantEntityBuyingPark : Bool
  participatingSpaceBps : Nat
  participatingOwnershipBps : Nat
  reachedBoth51On : Option Date
  individualTenantNotifiedAssessor : Bool

inductive Finding where
  | notShown | excluded | temporarilyProtected | pendingWithoutStay | escape | escapeOrSupplemental
  deriving DecidableEq, ToJson, Repr

def participated (a b : Nat) := a ≥ 5100 && b ≥ 5100

def deferred (start stop asOf : Date) (notice success : Bool) :=
  if success then Finding.excluded
  else if asOf.stamp < start.stamp then .notShown
  else if asOf.stamp ≤ stop.stamp then (if notice then .temporarilyProtected else .pendingWithoutStay)
  else .escape

def byEntity (marina : Bool) (x : Buy) : Finding :=
  if !x.tenantEntityBuyingPark || (!marina && x.day.stamp < 19850101) then .notShown
  else if (!marina && x.day.stamp < 19890101) || participated x.participatingSpaceBps x.participatingOwnershipBps
  then .excluded
  else if marina || x.day.stamp < 19980101 then .notShown
  else deferred x.day (ISO.afterMonths x.day 12) x.asOf x.individualTenantNotifiedAssessor
    (x.reachedBoth51On.any (fun y => ISO.within x.day 12 y && y.stamp ≤ x.asOf.stamp))

structure Spaces where
  firstPurchase : Date
  asOf : Date
  yearsParkOperating : Nat
  tenantPurchasePctBps : Nat
  formed50781lToOperateAndMaintain : Option Date
  notice : Bool

def bySpaces (p : Spaces) :=
  if p.firstPurchase.stamp < 19850101 || p.yearsParkOperating < 5 then Finding.notShown
  else deferred p.firstPurchase (ISO.afterMonths p.firstPurchase 12) p.asOf p.notice
    (p.tenantPurchasePctBps ≥ 5100 && p.formed50781lToOperateAndMaintain.any
       (fun d => ISO.within p.firstPurchase 12 d && d.stamp ≤ p.asOf.stamp))

structure Later where
  day : Date
  initiallyExcludedTenantEntity : Bool
  convertedOrForConversion : Bool
  otherwiseExcluded62or63or63_1or63_2 : Bool
  transferred : Nat
  denominatorIssuedOrUnissued : Nat
  assessedBefore2000 : Bool

def affected (marina : Bool) (x : Later) :=
  if (marina || x.day.stamp ≥ 19890101) && x.initiallyExcludedTenantEntity && !x.convertedOrForConversion &&
    !x.otherwiseExcluded62or63or63_1or63_2 && x.denominatorIssuedOrUnissued > 0 then
    some ((x.transferred:Rat)/x.denominatorIssuedOrUnissued) else none

def pastException (marina : Bool) (x : Later) :=
  !marina && (affected marina x).isSome && x.day.stamp < 20020101 && !x.assessedBefore2000

inductive TenantQuery where
  | bought (b : Buy) | spaces (s : Spaces) | later (s : Later)
  | reports (noRecordedDeeds individualHomeChanged : Bool)

inductive TenantEffect where
  | qualifying (v : Finding)
  | proRata (fraction : Option Rat) (separateAssessment2188_10 : Bool) (historical : Option String)
  | reports (annual : Bool) (statementIn30 : Bool) (missingReportSubject482 : Bool) (details : List String)

def purchaseRule (marina : Bool) : TenantQuery → TenantEffect
  | .bought b => .qualifying (byEntity marina b)
  | .spaces p => .qualifying (if marina then .notShown else bySpaces p)
  | .later x => .proRata (affected marina x) (!marina && (affected marina x).isSome)
    (if pastException marina x then some
     "Bar escape and supplemental. Correct base from 2002-01-01, provide valuation data, give senior/blind/disability notice. Cancel outstanding 2000-01-01 to 2002-01-01 assessments. No pre-2002 refunds." else none)
  | .reports noDeeds changed => .reports noDeeds (noDeeds && changed) (noDeeds && !marina)
    ["County assessor by Feb 1. Owners and addresses, situs, acquisition date. New home owner files §480 or §480.2.",
     if marina then "Include dock, berth and decal or serial number."
     else "Include space, HCD decal or serial number and license fee or local tax status for manufactured home. Cover bona fide affordable tenant purchases."]

def parks : Article "CA:62.1" := ⟨direct (fun _ => true) (purchaseRule false)⟩
def marinas : Article "CA:62.5" := ⟨direct (fun _ => true) (purchaseRule true)⟩

theorem marina_no_grace (x : Buy) (no : participated x.participatingSpaceBps x.participatingOwnershipBps = false) :
    byEntity true x = .notShown := by simp [byEntity,no]

-- §62.2. Fees in aggregate, first consideration plus separately
-- established accrued interest and taxes. Use a separately
-- interpreted limit if treatment of that addition is in dispute.
structure Resale where
  bought : Date
  asOf : Date
  disasterAreaLAStateAndFederalNorthridge : Bool
  intendedAtFilingInWriting : Bool
  originalConsideration : Nat
  allowableAccruedInterestAndTaxes : Nat
  tenantFeesBothTransfers : Nat
  tenantsHoldBothMajorities : Bool
  qualifyingFinal62_1Transaction : Option Date
  tenantSpaceLicensedEscrowContractOpened : Option Date

def specialLA (p : Resale) :=
  p.disasterAreaLAStateAndFederalNorthridge && 19911001 ≤ p.bought.stamp && p.bought.stamp < 19911031

def waitMonths (p : Resale) :=
  if specialLA p then 76 else if p.bought.stamp ≥ 19930101 then 36 else 18

def extraEscrow (p : Resale) :=
  p.bought.stamp ≥ 19950101 && p.tenantSpaceLicensedEscrowContractOpened.any
    (fun d => p.bought.stamp ≤ d.stamp && d.stamp < (ISO.afterMonths p.bought 36).stamp)

def secondSale (p : Resale) :=
  let duration := if extraEscrow p then 42 else waitMonths p
  let ok := p.tenantsHoldBothMajorities &&
    100*p.tenantFeesBothTransfers ≤ 15*p.originalConsideration+100*p.allowableAccruedInterestAndTaxes &&
    p.qualifyingFinal62_1Transaction.any (fun d => ISO.within p.bought duration d && d.stamp ≤ p.asOf.stamp)
  let found := deferred p.bought (ISO.afterMonths p.bought duration) p.asOf p.intendedAtFilingInWriting ok
  if found == .escape then Finding.escapeOrSupplemental else found

def intermediate : Article "CA:62.2" := ⟨direct (fun p : Resale => p.bought.stamp ≥ 19890101)
  (fun p => (secondSale p,if specialLA p then
    some "Applies 1995-96. No required refund Oct 1991–June 1995. §532(b)/75.11(d) periods from deemed report at month 76."
   else none))⟩

theorem require_notice (a b v : Date) (pending : a.stamp ≤ v.stamp ∧ v.stamp ≤ b.stamp) :
    deferred a b v false false = .pendingWithoutStay ∧ deferred a b v true false = .temporarilyProtected := by
  simp [deferred, Nat.not_lt.mpr pending.1,pending.2]

end TaxLaw.Replacement
