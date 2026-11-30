import TaxLaw.ExemptionComponents
import TaxLaw.ConversionRules
import TaxLaw.OtherExchanges

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
deriving instance Repr, ToJson, FromJson for Weather, Disposition.Reason, Substitute, Display, NoticeInterval,
  Conversion, Bought, MoneyEvent, Inside, Repossession

structure Recovery1033 where
  conversion : MoneyEvent
  unscheduledContentsInsuranceSeparate : Nat := 0
  directExchange : Option Bought := none
  carryoverBasis : Nat := 0
  recognizedTransferGainOrLoss : Int := 0
  unspentMoney : Nat := 0
  selectedPurchase : Nat := 0
  stockInside : Option Inside := none
  electionNotice : Option NoticeInterval := none
  lastGainYearAssessmentDeadlineIfEarlierPurchase : Option California.Date := none
  display : Option Display := none
  deriving Repr, ToJson, FromJson

namespace Recovery1033
def eligible (x : Recovery1033) :=
  let c := x.conversion.event
  involuntary c.reason && c.disposed.valid && c.firstGainYearCloses.valid && c.earliestThreat.all (·.valid) &&
    c.laterDateGranted.all (·.valid) && x.conversion.buys.all (fun p => p.date.valid) &&
    x.conversion.gain≤x.conversion.totalRealized

def money (x : Recovery1033) (ca : Bool) :=
  if !x.eligible || x.directExchange.isSome then none else some (moneyTerms ca x.conversion)

def lines (x : Recovery1033) : List EstimateLine :=
  let m := x.conversion
  let a := m.event
  let selected := m.buys[x.selectedPurchase]?
  let u := x.directExchange.orElse (fun _ => selected)
  let ok := x.eligible
  let direct := ok && x.directExchange.any (fun d => similarUse false a d && !forbidden d.parties)
  let t := metTest
  let prop := fun pred => t (ok && u.any pred)
  let z := x.money false
  let after := z.map fun p => basisByCost p.acceptedCosts p.deferred
  let window := conversionWindow false (u.map (boughtUnder a) |>.getD a)
  let v := x.electionNotice
  let notice := v.any (fun p => p.election && p.noticeOfReplacementOrIntentNotToReplace.valid)
  let d := (v.map (floorOnAssessment false)).getD a.disposed
  let inside := x.stockInside
  let cuts := inside.map steps
  let wet := match a.reason with | .livestockWeather w => some w | _ => none
  let land := condemned false a && !(u.any (·.stock))
  let display := x.display.bind (displayElection .federal)==some true
  let home := ok && a.disasterHomeOrContents
  let related := u.map (·.parties)
  let late := x.lastGainYearAssessmentDeadlineIfEarlierPurchase
  [t ok,baseLine direct 0,t z.isSome,
   knownDollars (z.map (·.recognized)) ++ knownDollars (z.map (·.deferred)),
   prop (fun p => p.date.stamp<a.disposed.stamp && p.heldAtDisposition),prop (·.costBasisPurchasedToReplace),
   numbers z.isSome window.1 ++ numbers z.isSome window.2,numbers z.isSome (replacementYears false (u.map (boughtUnder a) |>.getD a)),
   quarterDate a.laterDateGranted.isSome (a.laterDateGranted.getD d),t notice,quarterDate notice d,t notice,
   quarterDate (late.isSome && m.elected) (late.getD d),t ok,prop (fun s => s.stock && control80 s),quarterDate ok a.disposed,
   signedLine direct ((x.carryoverBasis:Int)-x.unspentMoney+x.recognizedTransferGainOrLoss),
   baseLine direct x.unspentMoney,signedLine direct x.recognizedTransferGainOrLoss,
   fractionAtRow (z.isSome && selected.isSome) (((after.bind (fun s => s.2[x.selectedPurchase]?)).getD 0),
     (after.map (·.1)).getD 1),
   knownDollars (inside.map (·.deferredOnStock)),knownDollars (inside.map (fun s => stockRemainder s-s.stockBasisAfter)),
   t cuts.isSome,knownDollars (cuts.map (·.1)),knownDollars (cuts.map (·.2.1)),knownDollars (cuts.map (·.2.2)),
   taxLine cuts.isSome "Stop at zero.",taxLine cuts.isSome "Apply proportionally within each class.",
   t (match a.reason with | .irrigationAcreageFederal => true | _ => false),
   t (match a.reason with | .livestockDisease => true | _ => false),
   numbers wet.isSome ((wet.map animalCount).getD 0),numbers (assistedWeather a.reason) 4,
   t (wet.any fun w => w.federalAssistance && w.continuesBeyondThree),prop (fun q => q.substituteLivestock.any specialFarmUse),
   prop (fun q => land && q.likeKindOrAdRealInterestHeldForBusinessOrInvestment),prop (·.stock),t display,
   t (x.display.any fun s => s.revokeRequested && s.agencyConsent),t (x.display.any (·.rigidPermanentPublicAd)),
   t display,numbers land 3,t home,baseLine (home && x.unscheduledContentsInsuranceSeparate>0) 0,
   t home,baseLine home m.totalRealized,prop (fun b => home && b.similarServiceOrUse),
   numbers home 4,prop (fun b => a.disasterInvestmentOrBusiness && b.tangibleBusinessType),
   t (home || a.disasterInvestmentOrBusiness),t home,t (related.any forbidden),t (related.any restricted),
   t (related.any (·.cCorporation)),t (related.any fun k => k.cPartnershipMaximumCapitalOrProfitPPM>500000),
   t (related.any fun k => k.totalPositiveRealizedInTaxYear>100000),t (related.any restricted),
   t (related.any (·.related267or707)),t (match a.reason with | .governmentStaffordOrFloodMitigation => true | _ => false),
   numbers ok 1223,numbers ok 1231,numbers home 121]
end Recovery1033

def repossessed1038 (p : Repossession) : List EstimateLine :=
  let heir := p.recognizedSellerUnder691Regulation
  let ok := p.sellerSecuredBySameRealAndReacquiredInSatisfaction || heir
  let home := ok && p.original121ExclusionAndResoldWithinYear
  let t := metTest
  let n := baseLine (ok && !home)
  let g := regained false p
  let bad := p.priorBadDebt
  let basis := match repossessionTerms false p with | .reacquired _ _ b _ => b | _ => 0
  [t ok,t ok,t ok,n 0,n (p.receiptsOtherThanBuyerDebt-p.alreadyIncludedGain),
   n p.receiptsOtherThanBuyerDebt,n p.alreadyIncludedGain,n g,n p.alreadyIncludedGain,n p.reacquiringCost,
   n p.originalNetSellingPrice,n g,n basis,n g,n p.reacquiringCost,n 0,t (bad>0),n bad,n (p.residualDebtBasis+bad),
   t home,t home,t home,taxLine home "Combine original and resale transactions under §121.",
   taxLine true "Reserved position.",t heir,t heir,baseLine (heir && !home) p.deduction691cButForThisRule]

def stockAfterTaking (year : Nat) : Recovery1033 :=
  let event : Conversion :=
    ⟨.seizedOrRequisitionOrCondemnationIncludingThreat,⟨2025,9,25⟩,none,⟨2025,12,31⟩,none,false,false,true⟩
  let replacement : Bought :=
    ⟨⟨year,12,31⟩,360000,true,false,true,true,800000,800000,false,false,none,false,⟨false,0,200000,false,false⟩⟩
  {conversion:=⟨event,400000,200000,true,[replacement]⟩}
def sellerAfterDefault : Repossession :=
  ⟨true,false,20250101,18000,6000,1500,65000,34000,21000,4000,0,false⟩

theorem control_purchase_uses_shorter_window :
    ((stockAfterTaking 2027).money false).map (·.recognized)=some 40000 ∧
    ((stockAfterTaking 2028).money false).map (·.recognized)=some 200000 ∧
    repossessionTerms false sellerAfterDefault=.reacquired 12000 4000 38500 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
