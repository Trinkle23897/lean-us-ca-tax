import TaxLaw.CrossBorderGift

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
deriving instance Repr, ToJson, FromJson for Succession.Earlier

structure RecipientGift where
  site : GiftSitus
  kind : Wealth.Kind
  givesSpousePower : Bool := false
  survivorWaiverBeforeDeath : Bool := false
  loanOfQualifiedArtwork : Bool := false
  exemptCharity : Bool := false
  foundation : Bool := false
  operatingFoundation : Bool := false
  relatedUse : Bool := false
  deriving Repr, ToJson, FromJson

namespace RecipientGift
def foundationBar (x : RecipientGift) := x.foundation && !x.operatingFoundation
def art (x : RecipientGift) := x.loanOfQualifiedArtwork && x.exemptCharity && !x.foundationBar && x.relatedUse
def disregard (x : RecipientGift) := x.art || x.survivorWaiverBeforeDeath || Wealth.direct x.kind
def minor (x : RecipientGift) : Bool × Bool × Bool × Bool :=
  match x.kind with
  | .minor a b c d => (decide (a<21),b,c,d)
  | _ => (false,false,false,false)
end RecipientGift

/-- The list covers this donor's transfers to one recipient. Other
donor's gifts allocated here by splitting enter as cents, by interest type.
Deductions for this group are amounts remaining after annual exclusion. -/
structure RecipientYear where
  donorDomestic : Bool
  year : Nat
  signs : GiftSigners
  toSpouse : Bool
  noncitizenEligibleGroup : Bool := false
  incomingPresentCents : Nat := 0
  incomingFutureCents : Nat := 0
  gifts : List RecipientGift
  deductionCents : Nat := 0
  otherTaxableCents : Nat := 0
  history : List Succession.Earlier := []
  adjustment2701 : Bool := false
  otherAvailableExclusion : Nat := 0
  usedReratedCents : Nat := 0
  specificAfter19760908 : Nat := 0
  deriving Repr, ToJson, FromJson

def giftPeriod (y : Nat) (d : Date) : Option GST.Period :=
  if !d.valid || d.year≥y then none
  else if d.year≥2025 then some (.annual d.year) else GST.period d

def indexedGiftAllowance (base increaseNum denominator : Nat) : Option Nat :=
  if denominator==0 then none
  else some (1000*(base*(denominator+increaseNum)/(denominator*1000)))

theorem annual_round_down :
    indexedGiftAllowance 10000 9999 10000=some 19000 ∧
    indexedGiftAllowance 10000 10000 10000=some 20000 := by decide +kernel

structure RecordedGiftBill where
  exclusion : Nat
  present : Nat
  future : Nat
  group : Nat
  taxable : Nat
  prior : Nat
  increase : Nat
  used : Nat
  due : Nat
  deriving Repr, ToJson

namespace RecipientYear
def allowance (x : RecipientYear) : Option Nat :=
  if x.year != 2025 && x.year != 2026 then none
  else if x.toSpouse && x.noncitizenEligibleGroup then some (if x.year==2026 then 194000 else 190000)
  else some 19000
def split (x : RecipientYear) (g : RecipientGift) :=
  x.donorDomestic && Succession.maySplit (x.signs.signatures x.year) x.toSpouse g.givesSpousePower
def amount (x : RecipientYear) (g : RecipientGift) : Option Nat := do
  guard (x.year==g.site.whenGiven.year && g.site.domestic==x.donorDomestic)
  let v ← g.site.valueGiven
  return if g.disregard then 0 else v*(if x.split g then 50 else 100)
def subtotal (x : RecipientYear) (later : Bool) : Option Nat := do
  let gifts ← (x.gifts.filter fun g=>Wealth.future g.kind==later).mapM x.amount
  let incoming := if later then x.incomingFutureCents else x.incomingPresentCents
  guard (incoming==0 || (x.donorDomestic && !x.toSpouse && Succession.splitConsent (x.signs.signatures x.year)))
  return incoming+gifts.sum
def prior (x : RecipientYear) : Option Nat := do
  guard (x.history.all fun h=>(giftPeriod x.year h.transfer).isSome)
  return 100*(← x.history.mapM Succession.earlierBase).sum
def cap (x : RecipientYear) : Option Nat := do
  if !x.donorDomestic then return 0
  let b ← transferBase x.year none
  return Wealth.tentativeCents (b+x.otherAvailableExclusion)
def bill (x : RecipientYear) : Option RecordedGiftBill := do
  let a ← x.allowance
  let p ← x.subtotal false
  let f ← x.subtotal true
  let prior ← x.prior
  let cap ← x.cap
  let group := (p-100*a)+f-x.deductionCents
  let now := group+x.otherTaxableCents
  let tax := GST.giftDifference prior now
  let used := min tax (cap-x.usedReratedCents-20*x.specificAfter19760908)
  return ⟨a,p,f,group,now,prior,tax,used,tax-used⟩

def cents (z : Option Nat) : EstimateLine :=
  installmentLine z.isSome (z.getD 0) ++ missingEstimate z.isNone "Verify year, scope and prior valuation."
def result (x : RecipientYear) (f : RecordedGiftBill → Nat) := cents (x.bill.map f)
def items (x : RecipientYear) : List EstimateLine :=
  let a := fun (p : RecipientGift → Bool) => metTest (x.gifts.any p)
  [x.result (·.taxable),x.result (fun b=>min b.present (100*b.exclusion)),
   knownDollars x.allowance,baseLine true 10000,numbers true 1997,baseLine true 1000,
   a (fun g=>g.minor.1 && !Wealth.future g.kind),a (fun g=>g.minor.2.1),
   a (fun g=>g.minor.2.2.1 && g.minor.2.2.2),a (fun g=>g.minor.2.2.1),a (fun g=>g.minor.2.2.2),
   taxLine false "Repealed (d).",a (fun g=>Wealth.direct g.kind),a (fun g=>Wealth.direct g.kind),
   a (fun g=>match g.kind with | .tuitionDirect q=>q | _=>false),
   a (fun g=>match g.kind with | .medicalDirect q=>q | _=>false),
   a (·.survivorWaiverBeforeDeath),a RecipientGift.art,a (fun g=>g.exemptCharity && !g.foundationBar),
   a (·.relatedUse),a (·.loanOfQualifiedArtwork),a (·.loanOfQualifiedArtwork),a RecipientGift.foundationBar]
def pastRows (x : RecipientYear) : List EstimateLine :=
  let valid := x.prior.isSome
  let old := x.history.filter (·.giftThenOrAdjustment2701d)
  let closed := old.filter (·.assessmentClosed)
  let d := fun (f : Succession.Earlier → Nat)=>baseLine valid (old.map f).sum
  [cents x.prior,numbers valid old.length,d (·.deductionsOfPeriod),
   d (fun h=>if h.transfer.year<1977 then h.availableSpecificExemptionThen else 0),
   d (·.periodAnnualExclusions),numbers true closed.length,metTest (!closed.isEmpty),
   metTest x.adjustment2701,knownDollars ((closed.mapM Succession.Earlier.valueFinallySettled).map List.sum),cents x.prior]
def taxRows (x : RecipientYear) : List EstimateLine :=
  let n := fun (low high : Nat)=> numbers true (x.history.filter fun h=>
    (giftPeriod x.year h.transfer).isSome && low≤h.transfer.year && h.transfer.year≤high).length
  [x.result (·.increase),x.result (fun b=>GST.tentative (b.prior+b.taxable)),
   x.result (fun b=>GST.tentative b.prior),cents x.prior,n 1932 1970,n 1971 1981,
   n 1982 (x.year-1),quarterDate true ⟨1932,6,7⟩,x.result (·.due) ++ taxLine true "Donor liable."]
def creditRows (x : RecipientYear) : List EstimateLine :=
  [x.result (·.used),cents x.cap,installmentLine x.donorDomestic x.usedReratedCents,
   numbers x.donorDomestic x.year,installmentLine x.donorDomestic (20*x.specificAfter19760908),x.result (·.increase)]
def filingRows (x : RecipientYear) : List EstimateLine :=
  let s := x.signs.signatures x.year
  let ok := x.donorDomestic && Succession.splitConsent s
  let t := metTest
  [rateAtRow (x.gifts.any x.split) 1 2,t s.bothConsentAllApplicableGifts,t ok,
   t (x.signs.whenConsent.year>x.year),t (s.signedByApril15OrRuleForDeceased || s.firstReturnNoEarlierFiled),
   t s.afterYearBeforeEitherDeficiencyNotice,t s.promptlyRevokedByApril15,quarterDate true (GiftSigners.cutoff x.year),
   t (!s.signedByApril15OrRuleForDeceased),taxLine ok "Joint and several liability for the calendar year."]
end RecipientYear

def childGroup (day : Nat) (kind : Wealth.Kind) : RecipientYear :=
  let site := {foreignDonor .tangible with citizenOrDomiciliary:=true,value:=38001,price:=0}
  { donorDomestic:=true,year:=2025,signs:=signTogether day,toSpouse:=false,
    gifts:=[{site:=site,kind:=kind},{site:=site,kind:= .tuitionDirect true}],
    history:=[⟨⟨2024,8,13⟩,true,13610000,true,some 13610000,0,0,0⟩],
    otherTaxableCents:=38000000,usedReratedCents:=538980000 }

set_option maxRecDepth 4000 in
theorem cent_left_after_splitting :
    (childGroup 15 .present).bill.map (·.group)=some 50 ∧
    (childGroup 15 .present).bill.map (·.due)=some 20 ∧
    (childGroup 16 .present).bill.map (·.due)=some 760040 ∧
    (childGroup 15 (.minor 20 true false true)).bill.map (·.due)=some 760020 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
