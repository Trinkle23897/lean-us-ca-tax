import TaxLaw.GenerationEvidence
import TaxLaw.BusinessDays

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure EstateSkip where
  recipient : RecipientClass
  directFromTrust : Bool
  netEstateValuation : GST.Value
  otherCharges : Nat
  priorExemptions : Nat
  allocation : Nat
  instrumentShiftsTax : Bool
  equivalentArrangementTotal : Option Nat := none
  previousGSTLevel : Option Int := none
  effectsAvoidance : Bool := false
  deriving Repr, ToJson, FromJson

inductive SkipOrigin where
  | gift (x : GST.Present) (birthAndFamily : Option BeneficiaryLevel)
  | trust (x : GST.FromTrust) (beneficiary : Option RecipientClass) (trustPaysAllTax : Bool)
  | estate (x : EstateSkip)
  deriving Repr, ToJson, FromJson

structure SkipTaxCase where
  origin : SkipOrigin
  transferred : Date
  terminationCausedByDeath : Bool := false
  extendedReturnDue : Option Date := none
  holidays : List Date := []
  foreignEstate : Bool := false
  anyDistributionWithPositiveRatioThisYear : Bool := false
  deriving Repr, ToJson, FromJson

structure SkipWork where
  occasion : GST.Occasion
  transfer : GST.Transfer
  valuation : GST.Value
  recipientValueCents : Nat
  reductionCents : Nat
  baseCents : Nat
  taxPaidByTrustCents : Nat
  fraction : GST.Fraction
  gstCents : Nat
  shiftsTax : Bool
  executorException : Bool
  gift : Option GST.GiftResult

def individualLevel : GST.Person → Option Int
  | .natural n => some n
  | _ => none

def skipWork (q : SkipTaxCase) : Option SkipWork := do
  guard (q.transferred.valid && q.transferred.year == 2025)
  match q.origin with
  | .gift x birth =>
    let mut g := x
    if let some relative := birth then
      let _ ← identifyRecipient (.individual relative)
      g := {g with nonSpouse := kinInput relative}
    let r ← (GST.present g).toOption
    let value := GST.valuedGift g.atGift g.consideration
    let p := GST.Person.natural r.level
    let o := GST.Occasion.mk (value>0) false p false false false false false p
    let net := if r.event.isSome then value-r.excludedAnnual else 0
    return ⟨o,⟨r.event,false,false,0,r.level,false⟩,
      ⟨.directOther,g.atGift,g.consideration,none,none⟩,100*value,0,100*net,0,
      ⟨r.allocatedNow,net⟩,r.gstDueCents,true,false,some r⟩
  | .trust x beneficiary all =>
    let mut t := x
    if let some assigned := beneficiary then
      let person ← identifyRecipient assigned
      let occasion := {t.occasion with
        recipientForDistribution := person,skipRecipientWithoutConduitForTrust := person}
      t := {t with occasion, recipientLevel := (individualLevel person).getD t.recipientLevel}
    let b := t.property
    let v := b.property
    guard (!GST.isDirect v.event && (v.allSimultaneousDeathTerminationsElect2032.isNone ||
      q.terminationCausedByDeath) && (!all || (v.event == .distribution && b.taxPaidByTrustOnDistribution==0)))
    let r ← (GST.assessTrust t).toOption
    let e : GST.Transfer := ⟨GST.event t.occasion,t.excludedAs2503e,
      t.previousGSTLevel.isSome,t.previousGSTLevel.getD 0,t.recipientLevel,t.effectsAvoidance⟩
    let rate := GST.rate t.applicableFraction
    let divisor := 1000000-rate
    let principal := 100*r.principalSubject
    -- If the trust bears every iteration of the additional distribution, T = rate * (principal + T).
    let paid := if all then (principal*rate + divisor/2)/divisor else 100*r.separateDistribution
    let tax := if all then paid else r.dueCents+r.furtherTaxCents
    return ⟨t.occasion,e,v,100*r.valueBeforeExpenses,
      100*(b.recipientExpenseDeterminationCollectionRefund+b.attributableDeductionsSimilarTo2053),
      principal+paid,paid,t.applicableFraction,tax,t.instrumentOverridesCh13,false,none⟩
  | .estate x =>
    let p ← identifyRecipient x.recipient
    let v := x.netEstateValuation
    let level := individualLevel p
    let kind := if x.directFromTrust then GST.Event.directTrust else .directOther
    guard (v.event == kind && v.allSimultaneousDeathTerminationsElect2032.isNone &&
      (x.previousGSTLevel.isNone || x.effectsAvoidance || level.isSome))
    let o := GST.Occasion.mk true x.directFromTrust p false false false false false p
    let e : GST.Transfer := ⟨GST.event o,false,x.previousGSTLevel.isSome,x.previousGSTLevel.getD 0,
      level.getD 0,x.effectsAvoidance⟩
    let maximum := GST.appraise v - x.otherCharges
    let active := (GST.determined e).isSome
    guard (x.priorExemptions+x.allocation≤Wealth.exclusion && x.allocation≤maximum &&
      (active || x.allocation==0))
    if let some total := x.equivalentArrangementTotal then
      guard (x.directFromTrust && maximum≤total)
    let executor := x.equivalentArrangementTotal.any (· < 250000)
    -- Schedule R, Parts II and III, line 9. Schedule R-1 uses the net-skip calculation.
    guard (!x.directFromTrust || executor || !x.instrumentShiftsTax)
    let unexempt := if active then maximum-x.allocation else 0
    let tax := if x.instrumentShiftsTax then unexempt*40 else (200*unexempt+3)/7
    let received := maximum*100 - if x.instrumentShiftsTax then 0 else tax
    return ⟨o,e,v,received,0,if active then received else 0,0,
      ⟨100*x.allocation,received⟩,tax,x.instrumentShiftsTax,executor,none⟩

structure SkipReport where
  event : Option GST.Event
  statutoryPayer : Option GST.Obligation
  returnFiler : String
  forms : List String
  paymentDueWithoutInterest : Option Date
  filingDue : Option Date
  zeroRatioPortionCents : Nat
  recipientPropertyCents : Nat
  subjectPortionCents : Nat
  taxAsDistributionCents : Nat
  roundedInclusionThousandths : Nat
  gstCents : Nat
  gift : Option GST.GiftResult
  deriving Repr, DecidableEq, ToJson

def skipByDeath (q : SkipTaxCase) :=
  match q.origin with | .estate _ => true | .trust _ _ _ => q.terminationCausedByDeath | _ => false

def skipResult (q : SkipTaxCase) : Option SkipReport := do
  let w ← skipWork q
  let event := GST.determined w.transfer
  let inc := GST.inclusion w.fraction
  let zeroRatio := if event.isSome then 100*(w.gift.map (·.excludedAnnual)).getD 0 else 0
  let out : SkipReport := ⟨event,event.map (GST.responsible · w.shiftsTax),"",[],none,none,
    zeroRatio,w.recipientValueCents,w.baseCents,w.taxPaidByTrustCents,inc,w.gstCents,w.gift⟩
  let some e := event | return out
  let estate := GST.isDirect e && skipByDeath q
  let r1 := e == .directTrust && !w.executorException
  let annual := Date.mk (q.transferred.year+1) 4 15
  let normal := if estate then ISO.afterMonths q.transferred 9 else annual
  let firstDue ← Returns.following normal q.holidays
  let extended := q.extendedReturnDue.getD firstDue
  guard (extended.valid && firstDue.stamp≤extended.stamp)
  let due ← Returns.following (if r1 then ISO.afterMonths extended 2 else extended) q.holidays
  let hasReport := inc>0 || q.anyDistributionWithPositiveRatioThisYear
  let (filer,forms) :=
    if estate && !r1 then ("Executor",[if q.foreignEstate then "706-NA" else "706 Schedule R"])
    else match e with
      | .distribution => if hasReport then ("Distributee",["706-GS(D)","Trustee 706-GS(D-1)"])
          else ("Trustee",["706-GS(D-1)"])
      | .termination => ("Trustee",["706-GS(T)"])
      | .directTrust => ("Trustee",["706 Schedule R-1","Executor copy with estate return"])
      | .directOther => ("Donor",["709"])
  return {out with
    returnFiler := filer, forms, filingDue := some due,
    paymentDueWithoutInterest := if w.gstCents>0 then some firstDue else none}

def skipImpositionRows (q : SkipTaxCase) : TradeRows :=
  let r := skipResult q
  [[checkIf r.isNone "Review 2025 single-share facts, elections and return deadlines",
    ratioIf (r.bind (·.event)).isSome ((r.map (·.gstCents)).getD 0) 100]]

def skipProductRows (q : SkipTaxCase) : TradeRows :=
  let r := skipResult q
  let e := r.bind (·.event)
  let inc := (r.map (·.roundedInclusionThousandths)).getD 0
  [[ratioIf e.isSome ((r.map (·.gstCents)).getD 0) 100, checkIf r.isNone "Verify valuation and classification"],
   [ratioIf e.isSome ((r.map (·.subjectPortionCents)).getD 0) 100],
   [ratioIf e.isSome (400*inc) 1000000,
    traceIf (skipByDeath q && e.any GST.isDirect) "Use Schedule R formula before rounding ratio"]]

def skipPayerRows (q : SkipTaxCase) : TradeRows :=
  let o := ((skipResult q).bind (·.statutoryPayer))
  let who := o.map (·.payer)
  let exception := (skipWork q).any (·.executorException)
  [[traceIf (who==some .recipient) "Transferee"],[traceIf (who==some .trustee) "Trustee",
    traceIf (o.isSome && exception) "Executor liable under §26.2662-1(c)(2)"],
   [traceIf (who==some .transferor) "Transferor"],[traceIf (o.any (·.chargeToTransferredProperty)) "Charge skip property"],
   [traceIf o.isSome "Apply §2661 liens and transferee liability"]]

def skipTransferRows (q : SkipTaxCase) : TradeRows :=
  let t := (skipWork q).map (·.transfer)
  let e := t.bind GST.determined
  let previous := t.any (·.taxedBefore)
  let same := t.any (fun v => v.earlierLevel≥v.nowLevel)
  let noAvoidance := t.any (fun v => !v.avoidsAnyGST)
  [[traceIf e.isSome "Generation-skipping transfer"],[traceIf (e==some .distribution) "Distribution"],
   [traceIf (e==some .termination) "Termination"],[traceIf (e.any GST.isDirect) "Direct skip"],
   [traceIf (t.any GST.exception) "Exclude this property"],[traceIf (t.any (·.hypothetical2503e)) "Medical or educational"],
   [traceIf (previous && same && noAvoidance) "Prior-tax exclusion"],[traceIf previous "Previously taxed"],
   [traceIf (previous && same) "Same or lower prior generation"],[traceIf (previous && noAvoidance) "No avoidance"]]

def skipOccasionRows (q : SkipTaxCase) : TradeRows :=
  let o := (skipWork q).map (·.occasion)
  let e := o.bind GST.event
  let term := e==some .termination
  let direct := e.any GST.isDirect
  [[traceIf term "Taxable termination"],[traceIf (o.any (fun c => c.terminatesInterest && c.immediateNonSkipInterest)) "Surviving non-skip interest"],
   [traceIf (o.any (fun c => c.terminatesInterest && !c.possibleLaterSkipIncludingTermination)) "No later skip"],
   [traceIf (term && o.any (·.linealDeathAndThisPortionDistributedForSkipPersons)) "Treat specified portion separately"],
   [traceIf (e==some .distribution) "Distribution after testing direct skip and termination"],
   [traceIf direct "Direct skip"],[traceIf direct "Chapter 11 or 12 transfer to skip person"],
   [traceIf (o.any (fun c => match c.skipRecipientWithoutConduitForTrust with
      | .trust .. => true | _ => false)) "Test trust without §2651(f)(2) look-through"]]

def skipTrustRows (q : SkipTaxCase) (distribution : Bool) : TradeRows :=
  let w := skipWork q
  let e := w.bind (fun s => GST.determined s.transfer)
  let on := if distribution then e==some .distribution else e==some .termination
  let dollars := fun (f : SkipWork → Nat) => ratioIf on ((w.map f).getD 0) 100
  [[dollars (·.baseCents)],[dollars (·.recipientValueCents)],[dollars (·.reductionCents)],
   [if distribution then dollars (·.taxPaidByTrustCents) else dollars (·.reductionCents)]]

def skipDistributionRows (q : SkipTaxCase) := skipTrustRows q true
def skipTerminationRows (q : SkipTaxCase) := skipTrustRows q false

def skipDirectRows (q : SkipTaxCase) : TradeRows :=
  let w := skipWork q
  [[ratioIf (w.any (fun x => (GST.determined x.transfer).any GST.isDirect))
    ((w.map (·.recipientValueCents)).getD 0) 100]]

def skipPropertyRows (q : SkipTaxCase) : TradeRows :=
  let v := (skipWork q).map (·.valuation)
  let estate := v.bind (·.grossEstateValueIncluding2032or2032A)
  let death := v.bind (·.allSimultaneousDeathTerminationsElect2032)
  [[valueIf (v.isSome && estate.isNone && death.isNone) ((v.map (·.atTransfer)).getD 0)],
   [valueIf estate.isSome (estate.getD 0)],[valueIf death.isSome (death.getD 0)],
   [valueIf v.isSome ((v.map GST.appraise).getD 0)]]

def skipRateRows (q : SkipTaxCase) : TradeRows :=
  let w := skipWork q
  let active := w.any (fun s => (GST.determined s.transfer).isSome)
  let f := (w.map (·.fraction)).getD ⟨0,0⟩
  [[ratioIf active (GST.rate f) 1000000],[ratioIf active 40 100],
   [ratioIf active (GST.inclusion f) 1000],[dateIf active q.transferred]]

def skipProcedureRows (q : SkipTaxCase) : TradeRows :=
  let active := (skipWork q).any (fun s => (GST.determined s.transfer).isSome)
  [[traceIf active "Applicable and consistent subtitle F rules including penalties"],
   [traceIf (active && !skipByDeath q) "Gift tax procedure"],[traceIf (active && skipByDeath q) "Estate tax procedure"]]

def skipReportRows (q : SkipTaxCase) : TradeRows :=
  let r := skipResult q
  let e := r.bind (·.event)
  let active := e.isSome
  let direct := e==some .directOther
  let due := (r.bind (·.filingDue)).getD q.transferred
  [[traceIf active "Apply prescribed return and time",checkIf r.isNone "Review return extension"],
   [traceIf active ((r.map (·.returnFiler)).getD "")],[dateIf active due],[dateIf direct due],
   [dateIf (active && !direct) due,traceIf (e==some .directTrust) "Regulatory deadline for direct skips from trusts"],
   traceIf active "Information returns under regulations" :: ((r.map (·.forms)).getD []).map (traceIf true)]

def trustTax (termination : Bool) : SkipTaxCase :=
  {origin := .trust (GST.trustCase termination) none false, transferred := ⟨2025,9,15⟩}

def giftTaxExample : SkipTaxCase :=
  {origin := .gift (GST.familyGift false false 0) none, transferred := ⟨2025,5,19⟩}

def deathSkip (propertyPays : Bool) : SkipTaxCase :=
  let x : EstateSkip := {
    recipient := trustWithMinor,directFromTrust := false,
    netEstateValuation := ⟨.directOther,500000,0,some 450000,none⟩,
    otherCharges := 50000, priorExemptions := 13940000,allocation := 50000,instrumentShiftsTax := !propertyPays}
  {origin := .estate x, transferred := ⟨2025,1,31⟩}

def insuranceSkip (total : Nat) : SkipTaxCase :=
  let x : EstateSkip := {
    recipient := .individual (unrelatedBirthday 2),directFromTrust := true,
    netEstateValuation := ⟨.directTrust,140000,0,none,none⟩,
    otherCharges := 0, priorExemptions := 13990000,allocation := 0,instrumentShiftsTax := false,
    equivalentArrangementTotal := some total}
  {origin := .estate x, transferred := ⟨2025,1,31⟩}

def taxBearingDistribution : SkipTaxCase :=
  let t := GST.trustCase false
  let t := {t with property := {t.property with taxPaidByTrustOnDistribution := 0}}
  {origin := .trust t none true,transferred := ⟨2025,9,15⟩}

theorem transferee_tax_paid_is_another_distribution :
    (skipResult taxBearingDistribution).map (·.gstCents) = some 4950000 ∧
    (skipResult (trustTax false)).map (·.gstCents) = some 4160000 := by decide +kernel

theorem net_skip_resolves_tax_on_principal :
    (skipResult (deathSkip true)).map (·.gstCents) = some 10000000 ∧
    (skipResult (deathSkip false)).map (·.gstCents) = some 14000000 := by decide +kernel

theorem reporting_threshold_for_deemed_trust :
    (skipResult (insuranceSkip 249999)).bind (·.filingDue) = some ⟨2025,10,31⟩ ∧
    (skipResult (insuranceSkip 250000)).bind (·.filingDue) = some ⟨2025,12,31⟩ := by decide +kernel

theorem gst_correctly_reduces_exemption :
    ((skipResult giftTaxExample).bind (·.gift)).map (·.gstDueCents) = some 7620000 ∧
    ((skipResult giftTaxExample).bind (·.gift)).map (·.taxableGiftCents) = some 45720000 := by decide +kernel

def jointSkipRule (k : String) (q : SkipTaxCase) : Option (Resolution SkipReport) := do
  guard (["US:2601","US:2602","US:2603","US:2611","US:2612","US:2613","US:2621",
    "US:2622","US:2623","US:2624","US:2641","US:2651","US:2661","US:2662"].contains k)
  let r ← skipResult q
  return .onlyWhen true r r

theorem jointSkip_exact (k : String) (q : SkipTaxCase) (r : SkipReport) :
    resolve (jointSkipRule k) q = some r ↔ permits (jointSkipRule k) q r :=
  prescribed_effect _ _ _

inductive SkipTaxQuestions where
  | imposition (facts : SkipTaxCase)
  | product (facts : SkipTaxCase)
  | payer (facts : SkipTaxCase)
  | transfer (facts : SkipTaxCase)
  | occasion (facts : SkipTaxCase)
  | distribution (facts : SkipTaxCase)
  | termination (facts : SkipTaxCase)
  | direct (facts : SkipTaxCase)
  | property (facts : SkipTaxCase)
  | rate (facts : SkipTaxCase)
  | procedure (facts : SkipTaxCase)
  | report (facts : SkipTaxCase)
  deriving Repr, ToJson, FromJson

def skipTaxPlan : SkipTaxQuestions → Plan TradeEffect
  | .imposition x => ⟨"US:2601",skipImpositionRows x⟩
  | .product x => ⟨"US:2602",skipProductRows x⟩
  | .payer x => ⟨"US:2603",skipPayerRows x⟩
  | .transfer x => ⟨"US:2611",skipTransferRows x⟩
  | .occasion x => ⟨"US:2612",skipOccasionRows x⟩
  | .distribution x => ⟨"US:2621",skipDistributionRows x⟩
  | .termination x => ⟨"US:2622",skipTerminationRows x⟩
  | .direct x => ⟨"US:2623",skipDirectRows x⟩
  | .property x => ⟨"US:2624",skipPropertyRows x⟩
  | .rate x => ⟨"US:2641",skipRateRows x⟩
  | .procedure x => ⟨"US:2661",skipProcedureRows x⟩
  | .report x => ⟨"US:2662",skipReportRows x⟩

abbrev skipTaxRule := readPlan skipTaxPlan
theorem skipTax_cases (k : String) (x : SkipTaxQuestions) (v : Judgments TradeEffect) :
    resolve (skipTaxRule k) x = some v ↔ permits (skipTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
