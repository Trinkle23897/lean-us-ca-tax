import TaxLaw.RecapturingForeignLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Capacity CreditCategory CreditYear HistoryFTC)

def lossExplanation904 (x : LossReallocation) (r : Option ReallocatedIncome) : List Finding :=
  let ok := r.isSome
  let stock := x.disposed.any coveredCFCStock
  let sold := x.disposed.isSome
  let f := fun (k : ReallocatedIncome → Nat) => optionalAmount (r.map k)
  let old := x.priorDomesticAllocatedFocal+x.priorDomesticAllocatedOther
  let adj := f (fun v => v.domesticRecaptureFocal + v.domesticRecaptureOther)
  let say := instructionIf ok
  let asset := instructionIf (ok && sold)
  let corp := instructionIf (ok && stock)
  -- Overall foreign loss and disposition rules.
  [f (·.ordinaryOFL),amountIf ok x.focalOverallForeignLoss,ratioIf ok x.foreignPercent 100,
   f (fun v => v.ordinaryOFL+v.oflOnRecognizedGain+v.supplementalGain),
   f (·.newForeignLossOther),say "Exclude the §172 deduction.",say "Remove specified uncompensated losses.",
   say "Exclude historical expropriation loss.",say "Exclude casualty and theft.",
   say "Only the uncompensated portion.",
   asset "Examine predominant foreign trade or business use.",f (·.supplementalGain),
   f (fun v => v.oflOnRecognizedGain+v.supplementalGain),
   asset "Use three years ending at disposition or shorter business use.",
   asset "Include gifts, distributions and nonrecognition events.",
   asset "Apply sale or exchange character to specially recognized income.",
   asset "Check implementing rules.",asset "Check the exceptions.",
   instructionIf (x.disposed.any (fun a => !a.materialFactor && !coveredCFCStock a)) "Immaterial asset.",
   instructionIf (x.disposed.any (·.domestic381)) "Covered domestic §381 transfer.",
   corp "Ignore immaterial-use exception.",
   ratioIf stock ((x.disposed.map (·.voteOrValueBeforeBP)).getD 0) 10000,
   instructionIf (stock && x.disposed.any preservedHolding) "Only ordinarily recognized gain is subject to the special stock rule.",
   instructionIf (stock && x.disposed.any (·.exchangedBasisOr351or721)) "Qualifying exchange.",
   instructionIf (stock && x.disposed.any (·.maintainedPercentage)) "Requisite interest preserved.",
   instructionIf (stock && x.disposed.any (·.receivedAssets332or368)) "Covered asset acquisition.",
   corp "Apply §957.",corp "Measure ownership under §958(a) and (b).",
   say "Apply the beneficiary loss rule to prior-year foreign trust accumulations separately.",
   -- Separate limitation loss accounts.
   f (·.newForeignLossOther),f (·.sllOffset),say "Recapture remaining separate losses after overall foreign losses.",
   balanceIf ok x.oldSLLFocalOwesOther,f (·.focalNet),
   balanceIf ok ((r.map (·.sllToOther)).getD 0) ++ say "Recharacterize income only. Foreign taxes retain category.",
   f (·.newDomesticToFocal) ++ f (·.newDomesticToOther),say "Track each limitation separately.",
   say "Use the §904(d)(1) categories.",f (·.focalNet),amountIf ok (-x.otherForeignCategory).toNat,
   say "Review additional disposition consequences for separate limitation losses.",
   -- Domestic loss recapture.
   adj,amountIf ok old,ratioIf ok x.domesticPercent 100,adj,
   say "Use annual domestic loss balances.",f (fun a => a.newDomesticToFocal+a.newDomesticToOther),
   say "Include losses offsetting foreign income in the credit year or preceding credit years by carryback.",
   say "In other years count only offsets by carryback to qualified years.",
   say "Domestic deductions exceeding domestic gross income, before future carrybacks.",
   say "A qualified year elects the credit.",f (·.domesticRecaptureFocal) ++ f (·.domesticRecaptureOther),
   say "Use the same income categories.",say "Coordinate domestic and foreign recharacterization.",
   ratioIf (ok && x.domesticBalancesAllPre2018) x.domesticPercent 100,
   amountIf (ok && x.domesticBalancesAllPre2018) old,
   instructionIf x.domesticBalancesAllPre2018 "Loss arose in a pre-2018 qualified year.",
   instructionIf x.domesticBalancesAllPre2018 "Balance remained unused entering 2018.",
   say "Expanded percentage election is available in 2018 through 2027."]

structure CreditLimitationFacts where
  basis : CeilingBasis
  category : CreditCategory
  representativeItem : CategoryAmount
  profitShare : DomesticProfitShare
  losses : LossReallocation
  availableNow : Nat
  preCreditTaxIncludingAnyRecognizedGain : Nat
  prior : HistoryFTC
  individualElection : Option SmallForeignCredit
  allocationsIncludedOnceInTargetCategory : Bool
  deriving Repr, ToJson, FromJson
def adjustedSources (x : CreditLimitationFacts) : Option ReallocatedIncome := do
  guard (capitalInputsValid x.basis && categoryReady x.representativeItem && profitShareReady x.profitShare &&
    x.allocationsIncludedOnceInTargetCategory)
  let (a,w) := adjustedCeilingBase x.basis
  let focal := a-redirectedAfterTreaty x.profitShare
  guard (focal ≥ 0)
  applyRecapture x.losses (w-focal-x.losses.otherForeignCategory) focal.toNat
def limitationAfterLosses (x : CreditLimitationFacts) : Option CreditYear := do
  let z ← adjustedSources x
  let cap : Capacity := ⟨x.category,x.availableNow,z.focalNet,z.usNet+z.focalNet+z.otherNet,
                           x.preCreditTaxIncludingAnyRecognizedGain,x.prior⟩
  ceilingWithElection cap x.individualElection
def limitationRows (x : CreditLimitationFacts) :=
  let r := limitationAfterLosses x
  limitationBackground x.basis r ++ passiveOrBusinessRows x.representativeItem ++
    lookThrough904Rows x.representativeItem ++ lossExplanation904 x.losses (adjustedSources x) ++
    domesticEarningsRows x.profitShare ++ simplerCreditRows x.individualElection r
def redirectedCredit (before : Nat) : CreditLimitationFacts :=
  ⟨{foreignExcludingCapital := 119000,worldwideExcludingCapital := 130000},.general,
    {kind := .defaultGeneral,gross := 29000,characterAllocationVerified := true},
    annualEPSource before,lossAccountsExample,18000,27300,⟨List.replicate 10 0,300⟩,none,true⟩
def smallPassiveTax (tax : Nat) : CreditLimitationFacts :=
  ⟨{foreignExcludingCapital := 900,worldwideExcludingCapital := 120000},.passive,
   {kind := .personalHolding,gross := 900,corporation := false,characterAllocationVerified := true},
   {annualEPSource 0 with otherwiseForeign := 0},
   {noSpecialCapitalOrGainRecaptureNoOtherLossAccounts := true},tax,15000,
   ⟨List.replicate 9 0++[140],100⟩,some ⟨true,false,true,true,tax,true⟩,true⟩
theorem ordered_credit_and_small_election :
    (limitationAfterLosses (redirectedCredit 10000)).map (·.usedCurrent) = some 15383 ∧
    (limitationAfterLosses (smallPassiveTax 300)).map (fun r => (r.usedCurrent,r.usedCarried,r.oldestToLatestNext.sum)) =
      some (300,0,140) ∧
    limitationAfterLosses (smallPassiveTax 301) = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
