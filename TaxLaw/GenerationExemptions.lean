import TaxLaw.GenerationTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace GSTInstances

deriving instance Repr, ToJson, FromJson for GST.Election2631, GST.Trust, GST.Choice, GST.Lifetime
deriving instance Repr, ToJson, FromJson for GST.Retro, GST.Weight
deriving instance Repr, ToJson, FromJson for GST.Parcel, GST.NonTaxable, GST.Severance
deriving instance Repr, ToJson, FromJson for GST.InclusionPeriod, GST.Dates, GST.Extension, GST.Relief, GST.RatioCase

end GSTInstances

def electGST (v : GST.Election2631) : Option Nat := do
  guard (v.earlierValidAllocations≤Wealth.exclusion)
  GST.elected v

def availableGSTRows (v : GST.Election2631) : TradeRows :=
  let a := electGST v
  [[valueIf a.isSome (a.getD 0),checkIf a.isNone "Verify transferor, authority and available exemption"],
   [traceIf (a.isSome || v.attemptsToRevoke) "Irrevocable"],
   [valueIf true Wealth.exclusion,valueIf true (GST.available v.earlierValidAllocations),
    traceIf (v.availableEstateDSUE>0) "No spousal portability of GST exemption"]]

structure LifetimeTransfer where
  calculation : GST.Lifetime
  -- Payments already included in the trust total. Exclude protected withdrawal
  -- rights under §2503(b), and assume unexercised powers, when entering these amounts.
  setDatesBefore46 : Nat := 0
  eventsExpectedBefore46 : Nat := 0
  protectedWithdrawalAndGeneralPowerFactsReviewed : Bool
  deriving Repr, ToJson, FromJson

def lifetimeAmount (q : LifetimeTransfer) : Option ((Nat × Nat) × Nat) := do
  let v := q.calculation
  guard (v.unallocatedBeforeEvent≤Wealth.exclusion &&
    (v.choice==.none || (v.choice==.declineDirect)==v.isDirectSkip) &&
    (!v.isDirectSkip || v.taxableUnder12) &&
    (v.inclusionPeriodEnds.isNone || v.inclusionPeriodEnds.any (fun t => t.1≥v.transferDayAndValue.1)))
  if let some t := v.toTrust then
    guard (q.protectedWithdrawalAndGeneralPowerFactsReviewed &&
      q.setDatesBefore46+q.eventsExpectedBefore46≤t.mustPayOrWithdrawBefore46IncludingExpectedEvents)
  GST.deemed v

inductive SkipAllocation where
  | timely (onDay estateDueWithExtensions : Nat) (inPrescribedManner : Bool)
  | lifetime (q : LifetimeTransfer)
  | beforeDeath (retro : GST.Retro)
  | remaining (earlierAllocated : Nat) (skips trusts : List GST.Weight)
  deriving Repr, ToJson, FromJson

def deemedTransferRows (a : SkipAllocation) : TradeRows :=
  let timely := match a with | .timely d due p => d≤due && p | _ => false
  let l := match a with | .lifetime q => some q | _ => none
  let t := l.map (·.calculation)
  let k := t.map (·.choice)
  let amt := l.bind lifetimeAmount
  let usable := amt.isSome
  let paid := (amt.map (·.2)).getD 0
  let d := usable && t.any (·.isDirectSkip)
  let i := usable && t.any GST.indirect
  let tr := t.bind (·.toTrust)
  let early : Nat := (tr.map (·.mustPayOrWithdrawBefore46IncludingExpectedEvents)).getD 0
  let date : Nat := (l.map (·.setDatesBefore46)).getD 0
  let events : Nat := (l.map (·.eventsExpectedBefore46)).getD 0
  let over := fun (f : GST.Trust → Nat) => tr.any (fun x => 4*f x>x.corpus)
  let val := fun (f : GST.Lifetime → Nat) => (t.map f).getD 0
  let opt := usable && (k==some .declineIndirect || k==some .declineCoveredTransfersToThisTrust)
  [[traceIf timely "Allocate through extended estate return deadline regardless of filing requirement"],
   [traceIf true "Use prescribed form and manner"],
   [valueIf d paid,checkIf (l.isSome && !usable) "Review elections, remaining balance and trust rights"],
   [valueIf d (val (·.unallocatedBeforeEvent))],[traceIf (d && k==some .declineDirect) "Decline direct allocation"],
   [valueIf i paid],[valueIf i (val GST.initial)],
   [traceIf i "Deduct earlier express allocations"],[valueIf i (val (·.additionalDirectThisYear))],
   [traceIf i "Deduct prior indirect allocations"],[traceIf i "Indirect skip"],
   [traceIf (usable && tr.any GST.gstTrust) "GST trust"],
   [valueIf (over (·.mustPayOrWithdrawBefore46IncludingExpectedEvents)) early],
   [valueIf (early>date+events) (Int.ofNat (early-date-events))],
   [valueIf (date>0) date],[valueIf (events>0) events],
   [traceIf (over (·.amountToSurvivorsOfIdentifiedPersonOver10YearsOlder)) "Survivor exception"],
   [traceIf (over (·.estateOrGeneralPowerIfDeathByEventIorII)) "Estate or general power exception"],
   [traceIf (tr.any (·.immediatelyInEstateOfNonSkipOtherThanTransferor)) "Non-skip estate exception"],
   [traceIf (tr.any (·.charitableLeadAnnuityOr664Remainder)) "Lead or remainder exception"],
   [traceIf (tr.any (·.deduction2522UnitrustAndNonSkipSurvivorPrincipal)) "Unitrust principal exception"],
   [traceIf (tr.isSome && usable) "Disregard protected withdrawals and assume powers unexercised"],
   [valueIf (i && (t.bind (·.inclusionPeriodEnds)).isSome) ((amt.map (·.1.2)).getD 0)],
   [traceIf (usable && k != some .none) "Operative election"],[traceIf opt "Decline automatic allocation"],
   [traceIf (opt && k==some .declineIndirect) "This transfer"],
   [traceIf (opt && k==some .declineCoveredTransfersToThisTrust) "Covered trust transfers"],
   [traceIf (usable && k==some .electGSTTrustForThisTransfer) "Elect GST trust treatment"],
   [traceIf (usable && k==some .declineIndirect) "Timely for transfer year or permitted later"],
   [traceIf (usable && (k==some .declineCoveredTransfersToThisTrust || k==some .electGSTTrustForThisTransfer))
      "Effective year timely return"]]

def deathAllocationRows (a : SkipAllocation) : TradeRows :=
  let x := match a with | .beforeDeath r => some r | _ => none
  let y := x.bind GST.retroactive
  let original := y.any (·.1)
  let w := match a with
    | .remaining p s t => if p≤Wealth.exclusion && (s++t).all (fun z => z.inclusionThousandths≤1000)
        then some (GST.atDeath (GST.available p) s t, s++t) else none
    | _ => none
  let prior := (y.map (·.2)).getD []
  let amounts := fun (p : GST.Prorata) =>
    p.numerators.map fun (n : Nat) => ratioIf true n (1000*p.denominator)
  let both := w.map (fun v => amounts v.1.1 ++ amounts v.1.2)
  let weights := w.map (fun v => v.2.map (fun k => ratioIf true (GST.nonExempt k) 1000))
  [[traceIf y.isSome "Eligible earlier transfers"],[traceIf (x.any (fun r =>
    r.nonSkip && r.currentOrPossibleFutureInterest)) "Current or future non-skip interest"],
   [traceIf y.isSome "Qualifying relative"],
   [traceIf (x.any (·.descendsFromGrandparentOfTransferorOrSpouseOrFormer)) "Grandparent line"],
   [traceIf (x.any (·.belowTransferor)) "Lower generation"],[traceIf (x.any (·.predeceasedTransferor)) "Prior death"],
   traceIf y.isSome "Chronological allocations" :: prior.map (fun (n : Nat) => valueIf true n),
   [traceIf original "Timely for death year"],[traceIf original "Use each original transfer value"],
   [traceIf original "Effective immediately before intervening death"],
   [valueIf original ((x.map (·.unusedImmediatelyBeforeDeath)).getD 0)],
   [traceIf (x.any (·.currentOrPossibleFutureInterest)) "Possible future income or corpus suffices"],
   [traceIf w.isSome "Remainder after allocation deadline"],
   [ratioIf w.isSome ((w.map (·.1.1.milliDollarsUsed)).getD 0) 1000],
   [ratioIf w.isSome ((w.map (·.1.2.milliDollarsUsed)).getD 0) 1000],
   traceIf w.isSome "Prorate within each group" :: both.getD [],
   traceIf w.isSome "Weight by nonexempt value" :: weights.getD []]

def allocationGSTRows (a : SkipAllocation) := deemedTransferRows a ++ deathAllocationRows a

structure InclusionCalculation where
  basis : GST.RatioCase
  direct : Bool := false
  nontaxableMedicalOrEducation : Nat := 0
  deriving Repr, ToJson, FromJson

def firstRatioRows (x : InclusionCalculation) : TradeRows :=
  let computed := match GST.ratio x.basis with | .ratio f .. => some f | _ => none
  let f := computed.getD ⟨0,0⟩
  let p := match x.basis with | .standard _ v => some v | _ => none
  let taxes := (p.map (·.attributableDeathTaxesActuallyRecovered)).getD 0
  let charity := (p.map (·.charitable2055or2522)).getD 0
  let s := match x.basis with | .severance v => some v | _ => none
  let split := s.map GST.splitAtAnyTime
  let qualifying := split.isSome && split != some .unqualified
  let computedRatio := computed.isSome
  [[ratioIf computedRatio (GST.inclusion f) 1000],[ratioIf computedRatio (GST.inclusion f) 1000],
   [ratioIf (computedRatio && !x.direct) (GST.rounded f) 1000],[ratioIf (computedRatio && x.direct) (GST.rounded f) 1000],
   [ratioIf computedRatio (GST.rounded f) 1000],[valueIf p.isSome f.exempt],[valueIf p.isSome f.adjustedValue],
   [valueIf p.isSome ((p.map (·.valueAtRequiredDate)).getD 0)],[valueIf p.isSome (taxes+charity:Nat)],
   [valueIf p.isSome taxes],[valueIf p.isSome charity],[traceIf qualifying "Separate resulting trusts"],
   [traceIf qualifying "Qualified severance"],[countIf (s.any GST.splitQualified) ((s.map (·.divisions)).getD 0)],
   [traceIf (s.any (·.fractionalDivision)) "Fractional division"],
   [traceIf (s.any (·.sameAggregateSuccession)) "Same succession"],
   [traceIf (split==some (.separateExemptAndFull 0 1000)) "Separate zero and full inclusion"],
   [traceIf (split==some .regulatorySeverance) "Permitted under regulations"],
   [traceIf qualifying "At any time with prescribed reporting"]]

def valueDateRows (x : InclusionCalculation) : TradeRows :=
  let d := match x.basis with | .timing t => some t | _ => none
  let h := d.map GST.dates
  let v := h.map (·.valuation)
  let gift := v==some .final12 || v==some .close
  let death := d.any (·.deathTransfer)
  let first := (h.map (·.firstEffective)).getD 0
  let filed := v==some .filed
  let n := match x.basis with | .nontaxable p => some p | _ => none
  let trust := n.any (·.toTrust)
  let amt := (n.map (·.annualAfterGiftSplittingOr2503e)).getD 0
  let ok := n.isSome && x.nontaxableMedicalOrEducation≤amt
  [[traceIf (h.any (fun t => !t.regulatoryRecomputation)) "Regular timing"],
   [traceIf gift "Timely or automatic"],[traceIf (v==some .final12) "Final gift value",
    traceIf (v==some .close) "ETIP close"],[countIf gift first],
   [traceIf (death && v==some .final11) "Final estate value",traceIf (v==some .distribution) "Distribution value"],
   [countIf death first],[traceIf filed "Late lifetime allocation"],
   [traceIf filed "Value at filing"],[countIf filed first],
   [traceIf (v==some .spouseEstate2044) "Final spouse estate value"],
   [valueIf ok ((n.map GST.zeroPortion).getD 0)],[traceIf trust "Require both trust safeguards"],
   [traceIf (trust && n.any (·.soleBeneficiaryDisregardingPermittedSupport)) "Only beneficiary for life"],
   [traceIf (trust && n.any (·.inBeneficiaryEstateIfTrustStillExists)) "In estate on death before trust ends"],
   [traceIf trust "Disregard §2652(c)(3) support"],[valueIf ok amt],
   [valueIf ok (amt-x.nontaxableMedicalOrEducation:Nat)],[valueIf ok x.nontaxableMedicalOrEducation]]

def trustAdditionRows (x : InclusionCalculation) : TradeRows :=
  let parcel := match x.basis with | .additional _ p .. => some p | _ => none
  let prior := match x.basis with
    | .additional a _ v y | .laterAllocationAfterPrevious a v y => some (a,v,y)
    | _ => none
  let (a,v,f) := prior.getD (0,0,⟨0,0⟩)
  let (n,d) := GST.pourAmount f v
  let newValue := (parcel.map GST.denominator).getD 0
  let ratio := GST.recompute a newValue v f
  let on := prior.isSome
  let late := on && parcel.isNone
  let lead := match x.basis with
    | .guaranteedCharitableAnnuityWith2055or2522Deduction b i val => some (b,i,val)
    | _ => none
  let (b,i,val) := lead.getD (0,0,0)
  [[traceIf parcel.isSome "Recompute at addition"],[ratioIf on (GST.rounded ratio) 1000],
   [ratioIf on (a*d+n:Nat) d],[valueIf on a],[ratioIf on n d],[valueIf on (newValue+v:Nat)],
   [valueIf parcel.isSome newValue],[valueIf parcel.isSome ((parcel.map (·.attributableDeathTaxesActuallyRecovered)).getD 0)],
   [valueIf parcel.isSome ((parcel.map (·.charitable2055or2522)).getD 0)],[valueIf on v],
   [ratioIf on n d],[valueIf on v],[ratioIf on (GST.rounded f) 1000],
   [traceIf late "Recompute"],[traceIf late "Late allocation"],[traceIf late "Prior allocation"],
   [ratioIf late (GST.rounded ratio) 1000],
   [ratioIf lead.isSome (GST.rounded ⟨b+i,val⟩) 1000],[valueIf lead.isSome (b+i:Nat)],
   [valueIf lead.isSome val],[valueIf lead.isSome i],[traceIf lead.isSome "Deduction rate"],
   [traceIf lead.isSome "Actual annuity term"],[traceIf lead.isSome "Lead trust definition"],
   [traceIf lead.isSome "Contains charitable lead annuity"],[traceIf lead.isSome "Deducted guaranteed annuity"],
   [checkIf lead.isSome "Adjust subsequent transfers under regulations"]]

def periodAllocationRows (x : InclusionCalculation) : TradeRows :=
  let d := match x.basis with | .timing t => some t | _ => none
  let etip := (d.bind (·.etip)).filter GST.exposed
  let h := d.map GST.dates
  let k := h.bind (·.earliestSkipIfSubjectToPeriod)
  let use := k.isSome
  let r := match x.basis with | .intent y => some y | _ => none
  let relief := r.map GST.relief
  let issue := r.map (·.issue)
  let ask := relief.any (·.requireProceduresIncludingEarlierTransfers)
  let low := relief.bind (·.deemedAllocation)
  [[traceIf use "Estate inclusion period"],[traceIf use "Defer allocation"],
   [traceIf use "Inter vivos"],[traceIf (use && etip.any (·.includibleImmediatelyOtherThan2035)) "Immediate inclusion"],
   [countIf use (k.getD 0)],[traceIf use "Inclusion-period valuation"],
   [traceIf (use && d.any (·.includedAtDeathOtherThan2035)) "Estate value"],
   [countIf (use && !(d.any (·.includedAtDeathOtherThan2035))) ((h.map (·.firstEffective)).getD 0)],
   [countIf use (k.getD 0)],[countIf (use && etip.bind (·.firstGST)==k) (k.getD 0)],
   [countIf (use && etip.bind (·.death)==k) (k.getD 0)],
   [traceIf (use && etip.any (·.spouseIncludibleAndNotExcepted)) "Include spouse"],
   [checkIf use "Recompute for estate inclusion under regulations"],
   [traceIf ask "Extension procedure"],[traceIf (issue==some .allocationB1Or2) "Allocation"],
   [traceIf (issue==some .election2632b3OrC5) "Election"],
   [traceIf ask "Comparable earlier-transfer relief"],[traceIf ask "Consider all facts including intent"],
   [valueIf low.isSome (low.getD 0)]]

def inclusionGSTRows (x : InclusionCalculation) :=
  firstRatioRows x ++ valueDateRows x ++ trustAdditionRows x ++ periodAllocationRows x

end TaxLaw.BusinessCreditsLaw
