import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRateBands

namespace TaxLaw.CheckFederalCapitalCharacter
open Lean StatutoryCheck

open CheckFederalRateBands (Mix)
open Taxable (Dividend Holding ClassAmounts eligibleCompany counted preferential)

-- One uniform payment attached to one lot. Split payments at the
-- limits under §§591, 404(k), 854, 857 and the related-payment rule.
def dated (h : Holding) :=
  h.bought.valid && h.exDividend.valid && h.soldOrHeldThrough.valid &&
  h.bought.stamp ≤ h.soldOrHeldThrough.stamp &&
  (h.riskReduced.map California.Date.stamp).eraseDups.length == h.riskReduced.length &&
  h.riskReduced.all California.Date.valid

def documented (p : Dividend) :=
  if !eligibleCompany p.company || p.relatedPaymentObligationOr591or404k then true
  else dated p.holding && p.eligibleAfter854and857 ≤ p.amount && p.takenAsInvestmentIncome ≤ p.amount

def qualified (p : Dividend) : Prop :=
  let c := p.company
  (c.domesticOrTreated7874b = true ∨
    (c.pficThisOrPreviousYear = false ∧ c.surrogateAfterStatutoryDate = false ∧
     (c.readilyTradableOnUSMarket = true ∨ c.usPossessionOrEligibleSatisfactoryTreatyWithInformationExchange = true))) ∧
  c.exempt501or521ThisOrPreviousYear = false ∧ p.relatedPaymentObligationOr591or404k = false ∧
  (if p.holding.preferredPeriodDays.any (· > 366) then 91 else 61) ≤ counted p.holding

noncomputable def qd (p : Dividend) := by
  classical
  exact if qualified p then min (p.amount-p.takenAsInvestmentIncome)
    (p.eligibleAfter854and857-p.takenAsInvestmentIncome) else 0

theorem per_payment (d : Dividend) : preferential d = qd d := by
  classical
  have h : Taxable.qualifies d = true ↔ qualified d := by
    simp only [qualified,Taxable.qualifies,Bool.and_eq_true,PersonalLaw.issuer_exclusions,Taxable.radius]
    split <;> grind
  simp only [preferential,qd,← h]
  split <;> omega

-- A short-term loss on these shares changes character up to
-- their aggregate extraordinary qualified dividends.
structure Extraordinary where
  lossOtherwiseShort : Nat
  aggregateQualified1059c : Nat
  deriving Repr, ToJson, FromJson

def longInstead (d : Extraordinary) := Taxable.longLoss d.lossOtherwiseShort d.aggregateQualified1059c
def shifted (d : Extraordinary) := d.lossOtherwiseShort - (d.lossOtherwiseShort-d.aggregateQualified1059c)

theorem recharacterized (d : Extraordinary) : longInstead d = shifted d := by
  simp only [longInstead,Taxable.longLoss,shifted]
  omega

inductive Through where
  | ric | reit | sCorp | partnership | estate | trust | commonTrustFund | electingFund
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Collectible where
  | direct408m (heldOverYear capitalAsset : Bool) (recognized : Int)
  | saleOfInterest (entity : Through) (gainFromUnrealizedAppreciation : Nat)
  | reportedLongTermItem (entity : Through) (recognized : Int)
  deriving Repr, ToJson, FromJson

def collectible : Collectible → Int
  | .direct408m long capital money => if long && capital then money else 0
  | .saleOfInterest p n => if [Through.sCorp,.partnership,.trust].contains p then n else 0
  | .reportedLongTermItem _ b => b

def deemedGain : Collectible → Int
  | .direct408m true true n | .reportedLongTermItem _ n => n
  | .saleOfInterest .sCorp g | .saleOfInterest .partnership g | .saleOfInterest .trust g => g
  | _ => 0

theorem attributed (t : Collectible) : collectible t = deemedGain t := by
  cases t with
  | direct408m a b g => cases a <;> cases b <;> rfl
  | saleOfInterest p n => cases p <;> rfl
  | reportedLongTermItem => rfl

-- Taxable short and long totals already include the collectible,
-- depreciation and QSBS figures, net of recognized exclusions.
structure Ledger where
  shortBefore1059 : Int := 0
  longBefore1059 : Int := 0
  extraordinary : List Extraordinary := []
  dividends : List Dividend := []
  collectibles : List Collectible := []
  percentageLimited1202 : Nat := 0
  carry1212b1B : Nat := 0
  eligibleDepreciation1250Ex1231 : Nat := 0
  eligibleDepreciation1250From1231 : Nat := 0
  netGain1231 : Nat := 0
  gainElectedAsInvestmentIncome : Nat := 0
  deriving Repr, ToJson, FromJson

def netShort (p : Ledger) := p.shortBefore1059 + (p.extraordinary.map longInstead).sum
def netLong (p : Ledger) := p.longBefore1059 - (p.extraordinary.map longInstead).sum

def character (p : Ledger) : Mix :=
  let short := (-netShort p).toNat
  let collect := (p.collectibles.map collectible).sum
  let c : ClassAmounts :=
    ⟨collect.toNat,p.percentageLimited1202,0,(-collect).toNat,short,p.carry1212b1B,
      p.eligibleDepreciation1250Ex1231 + p.eligibleDepreciation1250From1231,
      p.eligibleDepreciation1250From1231,p.netGain1231⟩
  let rates := Taxable.classes c
  ⟨(netLong p).toNat-short-p.gainElectedAsInvestmentIncome,(p.dividends.map preferential).sum,rates.1,rates.2⟩

noncomputable def sectionH (p : Ledger) : Mix :=
  let shortTerm := p.shortBefore1059+(p.extraordinary.map shifted).sum
  let capital := min (p.longBefore1059-(p.extraordinary.map shifted).sum) (p.longBefore1059+p.shortBefore1059)
  let special := (p.collectibles.map deemedGain).sum + p.percentageLimited1202 +
      min shortTerm 0 - p.carry1212b1B
  let depreciation := p.eligibleDepreciation1250Ex1231 + min p.eligibleDepreciation1250From1231 p.netGain1231
  ⟨(capital-p.gainElectedAsInvestmentIncome).toNat,(p.dividends.map qd).sum,special.toNat,
    ((depreciation : Int)+min special 0).toNat⟩

theorem rate_characters (p : Ledger) : character p = sectionH p := by
  simp only [character,sectionH,netShort,netLong,Taxable.classes,
    funext per_payment,funext attributed,funext recharacterized,Mix.mk.injEq,true_and]
  omega

theorem short_long_interaction :
    character {
      shortBefore1059 := -1000,longBefore1059 := 3000,
      extraordinary := [⟨400,500⟩],percentageLimited1202 := 700,carry1212b1B := 500,
      collectibles := [.direct408m true true 250,.saleOfInterest .ric 9000],
      eligibleDepreciation1250From1231 := 1300,netGain1231 := 1100} = ⟨2000,0,0,950⟩ := by decide +kernel

end TaxLaw.CheckFederalCapitalCharacter
