import TaxLaw.ElectedPeriod
import TaxLaw.PartnerStepUp

namespace TaxLaw.Accounts
open SourceReading Lean

structure Kind where
  loss : Bool
  laterPayment : Bool
  timelyOptOutOrConsent : Bool
  inventoryPersonal : Bool
  regularDealer : Bool
  farm : Bool
  electedEligibleLotsOrTimeshares : Bool
  revolvingPersonal : Bool
  recognizedMarket : Bool
  relatedDepreciable : Bool
  noAvoidanceEstablished : Bool
  deriving Repr, ToJson, FromJson

def qualifies (x : Kind) :=
  !x.loss && x.laterPayment && !x.timelyOptOutOrConsent && !x.inventoryPersonal &&
  (!x.regularDealer || x.farm || x.electedEligibleLotsOrTimeshares) &&
  !x.revolvingPersonal && !x.recognizedMarket &&
  (!x.relatedDepreciable || x.noAvoidanceEstablished)

/-- Fixed consideration; §121 exclusion and recapture separately
    determined. Contract principal is net of actual and imputed interest. -/
structure Deal where
  price : Nat
  assumedDebt : Nat
  adjustedCost : Nat
  sellingExpense : Nat
  annualRecapture : Nat
  homeExclusion : Nat
  deriving Repr, ToJson, FromJson

def recoverable (d : Deal) := d.adjustedCost + d.sellingExpense + d.annualRecapture
def assumedPayment (d : Deal) := d.assumedDebt - recoverable d
def contract (d : Deal) := d.price - min d.assumedDebt (recoverable d)
def profit (d : Deal) := d.price - recoverable d - d.homeExclusion
def paidGain (d : Deal) (toDate : Nat) :=
  DRD.ratio (min toDate (contract d)) (contract d) (profit d)

structure Later where
  relatedFirst : Bool
  withinTwoYearsAdjusted : Bool
  marketable : Bool
  redeemedByIssuer : Bool
  compulsoryOrAfter : Bool
  eitherDiedEarlier : Bool
  provesNoAvoidance : Bool
  secondAmountsThroughNow : Nat
  deriving Repr, ToJson, FromJson

def secondary (q : Later) (price accounted : Nat) :=
  if q.relatedFirst && (q.withinTwoYearsAdjusted || q.marketable) &&
    !(q.redeemedByIssuer || q.compulsoryOrAfter || q.eitherDiedEarlier || q.provesNoAvoidance)
  then min price q.secondAmountsThroughNow - accounted else 0

inductive Event where | tax (k : Kind) (sale : Deal) (principalFirstYear : Nat)
  | resold (q : Later) (price paid : Nat)
def firstHit : Event → Nat
  | .tax k d cash =>
    d.annualRecapture + if qualifies k then paidGain d (cash+assumedPayment d) else profit d
  | .resold q total paid => secondary q total paid

def domesticSale : Article "US:453" := ⟨direct
  (fun w => match w with
    | .tax k d _ => !k.loss && d.price ≥ recoverable d + d.homeExclusion && d.assumedDebt ≤ d.price
    | .resold .. => true)
  firstHit⟩

theorem sale_basis (x : Deal) (ok : x.assumedDebt ≤ x.price) :
    assumedPayment x + (x.price-x.assumedDebt) = contract x ∧ profit x ≤ contract x := by
  unfold assumedPayment contract profit; omega

theorem no_double (q : Later) (price paid : Nat) :
    secondary q price paid ≤ price-paid := by unfold secondary; split <;> omega

def condemnation : Article "CA:24668.1" := ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1)
  (fun q => q.2.2)⟩

structure Large where
  totalSalePriceGrouped : Nat
  farmingUseOrProduction : Bool
  personalUseIndividual : Bool
  dealerTimeshareLots : Bool
  outstandingAtOriginationYearEnd : Bool
  originFaceGrouped : Nat
  unrecognizedNow : Nat
  deriving Repr, ToJson, FromJson

def relevant (q : Large) := q.totalSalePriceGrouped > 150000 &&
  !(q.farmingUseOrProduction || q.personalUseIndividual || q.dealerTimeshareLots)

def surcharge (q : Large) (highestBP interestBP : Nat) :=
  if relevant q && q.outstandingAtOriginationYearEnd && q.originFaceGrouped > 5000000 then
    DRD.ratio ((q.originFaceGrouped-5000000)*interestBP*highestBP)
      (q.originFaceGrouped*100000000) q.unrecognizedNow
  else 0

/-- §453A(d) and (c) have DIFFERENT thresholds. Events ordered by time. -/
def securityPayment (q : Large) (debtSecured received lawNow balance netProceeds : Nat) :=
  if relevant q && max debtSecured received ≤ lawNow then min balance netProceeds else 0

def saleCharge : Article "US:453A" := ⟨direct (fun _ => true)
  (fun x : Large × Nat × Nat × Nat × Nat × Nat × Nat × Nat =>
    (surcharge x.1 x.2.1 x.2.2.1, securityPayment x.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2))⟩
def localCharge : Article "CA:17560" := ⟨direct (fun _ => true)
  (fun x : Large => surcharge x 1230 700)⟩
def localFirmCharge : Article "CA:24667" := ⟨direct (fun _ => true)
  (fun x : Large × Bool × Bool => surcharge x.1 (if x.2.1 then
    (if x.2.2 then 350 else 150) else SmallFirm.cRate true x.2.2) 700)⟩

def abc (paid : Nat) : Large :=
  let s := Deal.mk 15000000 0 0 500000 0 0
  ⟨s.price,false,false,false,true,14000000,profit s-paidGain s paid⟩

theorem original_fraction :
    surcharge (abc 1000000) 2100 600 = 109620 ∧
    surcharge (abc 6000000) 2100 800 = 93960 ∧
    surcharge (abc 15000000) 2100 800 = 0 := by decide +kernel

theorem cheaper_sales (q : Large) (h : q.totalSalePriceGrouped ≤ 150000) (i r : Nat) :
    surcharge q i r = 0 ∧ ∀ a b c d p, securityPayment q a b c d p = 0 := by
  have h' : relevant q = false := by simp [relevant, Nat.not_lt.mpr h]
  simp [surcharge,securityPayment,h']

inductive Transfer where
  | deathNot691 | liquidation337 | spousalNotTrust | sold | cancel (related : Bool)
  | other
  deriving DecidableEq

structure Note where
  disposition : Transfer
  realized : Nat
  market : Nat
  face : Nat
  gainIfPaid : Nat

def moved (x : Note) :=
  let basis := x.face - x.gainIfPaid
  let amount := match x.disposition with
    | .sold => x.realized
    | .cancel true => max x.market x.face
    | _ => x.market
  if [.deathNot691,.liquidation337,.spousalNotTrust].contains x.disposition then (0:Int)
  else (amount:Int)-basis

def noteSale : Article "US:453B" := ⟨direct (fun x => x.gainIfPaid ≤ x.face) moved⟩
def retainedLifeRule : Article "CA:17567" := ⟨direct (fun b : Bool => b)
  (fun _ => "use453BeBeforeTCJA13512b1")⟩
def retainedForFirm : Article "CA:24670" := ⟨retainedLifeRule.rule⟩

structure Depart where
  ceasesCh2Or3 : Bool
  transfersToReorganizationPartySameChapter : Bool
  nonprofitCemeteryExempt : Bool
  lastTaxYear : Nat
  cessationDay : Nat
  notYetReported : Nat
def skips (x : Depart) := x.transfersToReorganizationPartySameChapter || x.nonprofitCemeteryExempt
def branch (applies special : α → Bool) (standard exceptionFn : α → β) :=
  checked applies special standard exceptionFn
    (fun x => if special x then exceptionFn x else standard x) (fun _ _ => rfl)

def endLocalTax : Article "CA:24672" :=
  ⟨branch Depart.ceasesCh2Or3 skips (fun x => some (x.lastTaxYear,x.notYetReported,x.cessationDay)) (fun _ => none)⟩

theorem related_cancellation (x : Note) (h : x.disposition = .cancel true)
    (m : x.gainIfPaid ≤ x.face) : (x.gainIfPaid:Int) ≤ moved x := by
  simp [moved,h]; omega

end TaxLaw.Accounts
