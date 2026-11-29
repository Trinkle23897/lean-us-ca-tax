import TaxLaw.AssessmentJudgment
namespace TaxLaw.OwnerRedemption
open SourceReading Procedure Merchants Lean
-- One separately valued parcel with its distinct annual default amounts.
-- The dates left open by the literal inequalities in §4102(d) require review.
def fee (atDefault : Date) : Option Nat :=
 let d := atDefault.stamp
 if !atDefault.valid || d==19470613 || d==19790101 then none else
 if d<19470613 then some 0 else if d<19690613 then some 150 else
 if d<19790101 then some 200 else if d<19840101 then some 500 else some 1500
def total (tax charges redemption feeCents : Nat) := tax+charges+redemption+feeCents
def monthIndex (d : Date) := d.year*12+d.month
def previousEnd (d : Date) : Date :=
 if d.month=1 then ⟨d.year-1,12,31⟩ else months ⟨d.year,1,31⟩ (d.month-2)
abbrev Moment := Secured.Moment
def shifted (last firstOpen : Date) (close : Nat) (redeem : Moment) :=
 last != firstOpen && redeem.value ≤ (Secured.Moment.mk firstOpen close).value
theorem through_close (last first : Date) (close : Nat) (h : last ≠ first) :
 shifted last first close ⟨first,close⟩ = true := by simp [shifted,h]
def monthCount (y : Nat) (redeemed : Date) (carried : Bool) :=
 (monthIndex redeemed + if carried then 0 else 1) - (y*12+7)
structure Owed where
 julyYear : Nat
 defaultCents : Nat
 deriving Repr,ToJson,FromJson
structure SaleCharges where
 section36914Recorded : Bool
 beforeProposedAndWithin90 : Bool
 unsoldOnAbstract : Bool
 lawfulNoticeCost : Nat
 recorderUnder273613 : Nat
 requiredPersonalContactCost : Nat
 authorized3702Or3798CostCollectedBeforeSale : Nat
 deriving Repr,ToJson,FromJson
def extra (c : SaleCharges) :=
 (if c.section36914Recorded then
    c.lawfulNoticeCost+c.recorderUnder273613+c.requiredPersonalContactCost+
      (if c.beforeProposedAndWithin90 || c.unsoldOnAbstract then 15000 else 0)
   else 0) + c.authorized3702Or3798CostCollectedBeforeSale
theorem no_recording (c : SaleCharges) (h : c.section36914Recorded=false) :
 extra c=c.authorized3702Or3798CostCollectedBeforeSale := by simp [extra,h]
structure Arrears where
 defaultYear : Nat
 earlierYearTaxes : List Owed
 penaltiesAndCosts : Nat
 saleCosts : SaleCharges
 backTaxesIncludingInterestPaid : Nat
 redemptionEffective : Moment
 businessCloseMinute : Nat
 legalAndBoardClosures : List Date
 hearingOrBankruptcyClaim : Bool
 oneParcelAllChargesDefaultAndTimeVerified : Bool
 deriving Repr,ToJson,FromJson
structure Payoff where
 monthsByYear : List Nat
 principal : Nat
 redemptionCharges : Nat
 saleFees : Nat
 payableAfterCredits : Nat
 penaltiesAsInterest : Bool
 rescind36914OnRedemption : Bool
 deriving Repr,DecidableEq,ToJson
def grossPenalties (x : Owed) (count : Nat) := x.defaultCents*count*15
def subtractCredit (computed back : Nat) := computed-back
theorem credit_reconciles (gross back : Nat) :
 subtractCredit gross back + min back gross = gross := by unfold subtractCredit; omega
def payoff (a : Arrears) : Except String Payoff := do
 let d := a.redemptionEffective.day
 let years := a.earlierYearTaxes.map Owed.julyYear
 if !a.oneParcelAllChargesDefaultAndTimeVerified || !d.valid || d.year !=2025 ||
      a.businessCloseMinute≥1440 || a.redemptionEffective.minute≥1440 ||
      !a.legalAndBoardClosures.all (·.valid) || a.defaultYear<2010 ||
      !years.contains a.defaultYear || years.eraseDups.length !=years.length ||
      !years.all (fun y => y≥a.defaultYear && y*12+7≤monthIndex d) then
   throw "Check default years, one-parcel scope, right to redeem, and local time."
 let last := previousEnd d
 let some shiftedTo := Returns.following last a.legalAndBoardClosures
   | throw "No next business day verified."
 if monthIndex shiftedTo>monthIndex d then throw "Prolonged closure needs review."
 let periods := years.map (fun y =>
   monthCount y d (shifted last shiftedTo (if y=a.defaultYear then a.businessCloseMinute else 1020)
     a.redemptionEffective))
 let some cost := fee ⟨a.defaultYear,7,1⟩ | throw "Review redemption fee."
 let taxes := (a.earlierYearTaxes.map Owed.defaultCents).sum
 let byYear := a.earlierYearTaxes.zipWith grossPenalties periods
 if byYear.any (fun n => n%1000!=0) then throw "Confirm county rounding of fractional cents."
 let charge := byYear.sum/1000
 let other := extra a.saleCosts
 let gross := total taxes a.penaltiesAndCosts charge cost + other
 if a.backTaxesIncludingInterestPaid>gross then throw "Review excess credit."
 return ⟨periods,taxes,charge,other,subtractCredit gross a.backTaxesIncludingInterestPaid,
          a.hearingOrBankruptcyClaim,a.saleCosts.section36914Recorded⟩
def stillRedeem : Article "CA:4101" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (defaulted,terminated) := q
    defaulted && !terminated)⟩
def lawfulPay : Article "CA:4102" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat =>
    let (whenDefault,tax,other,penalty) := q
    (fee whenDefault).map (total tax other penalty))⟩
def accrual : Article "CA:4103" :=
  ⟨onFacts payoff⟩
def saleExpense : Article "CA:4112" :=
  ⟨onFacts (fun c : SaleCharges => (extra c,c.section36914Recorded))⟩
def allPlans : Article "CA:4336" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (gross,backIncludingInterest) := q
    subtractCredit gross backIncludingInterest)⟩
def restarting : Article "CA:4337" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (priorDefault,newFirstPaid,totalBackWithInterest) := q
    (if priorDefault && newFirstPaid then totalBackWithInterest else 0,false))⟩
end TaxLaw.OwnerRedemption
