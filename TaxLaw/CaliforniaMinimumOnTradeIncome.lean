import TaxLaw.FederalRateYears
import TaxLaw.CaliforniaOptionLimit

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open FinancingLaw (HouseholdP IndividualTMT Spike AMTItem OptionP scheduleP statePortion)
open TaxCode.Individual (Filing)

def phaseGroup : HouseholdP → Filing
  | .joint => .mfj
  | .survivor => .qss
  | .unmarried => .single
  | .marriedSeparate | .estateOrTrust => .mfs

structure MinimumBasisCA where
  year : Nat
  family : HouseholdP
  worldBeforeBusinessCorrection : Int
  businesses : Option Alt.AllTrades
  nrWorldAfterAdjustments : Option (List AMTItem)
  limitedChildEarnings : Option Nat
  priorLawExemptionAndFilingAdjustment : Option (Nat × Int)
  taxBeforeCredits : Nat
  excluded17560 : Nat
  indexChange : Option Spike
  stateOption : Option OptionP
  deriving Repr,ToJson,FromJson

def tradeCorrectedCA (x : MinimumBasisCA) :=
  x.worldBeforeBusinessCorrection + (x.businesses.map Alt.change).getD 0

def annualBasisCA (x : MinimumBasisCA) : Option IndividualTMT := do
  guard (x.businesses.all Alt.valid && x.excluded17560 ≤ x.taxBeforeCredits)
  let f := phaseGroup x.family
  let w := tradeCorrectedCA x
  let (base,exempt) ← if x.year==2025 then
    let amti := if x.family==.estateOrTrust then w else California.fullAMTI f w
    some (amti,(California.amtExemption f amti x.limitedChildEarnings).toNat)
  else x.priorLawExemptionAndFilingAdjustment.map fun z => (w+z.2,z.1)
  let source := x.nrWorldAfterAdjustments.map fun rows => (rows.map statePortion).sum
  guard (x.nrWorldAfterAdjustments.all (fun rows => (rows.map (·.adjusted)).sum == base) &&
    !(base≤0 && source.any (· > 0)))
  return ⟨x.year,base,exempt,source,x.taxBeforeCredits,x.excluded17560⟩

def stateMinimumComparison (x : MinimumBasisCA) := (annualBasisCA x).bind scheduleP

def taxAndWhereEarned (x : MinimumBasisCA) : List EstimateLine :=
  let p := stateMinimumComparison x
  let (tent,added) := p.getD (0,0)
  let ok := p.isSome
  let y := x.year
  let rate := fun (a : Bool) => [clause a False (Effect.rate ((Alt.taxRateCA y).getD 0) 10000)]
  let reg := Alt.anyRegular x.taxBeforeCredits x.excluded17560
  let l := x.nrWorldAfterAdjustments.getD []
  let nr := ok && x.nrWorldAfterAdjustments.isSome
  let sumType := fun (f : AMTItem → Bool) => [clause nr False (Effect.signedDollars
    (((l.filter f).map statePortion).sum))]
  [baseLine ok added.toNat ++ missingEstimate (!ok) "Reconcile receipts, historical law and state source to worldwide AMTI",
   baseLine ok tent.toNat,baseLine ok reg,taxLine ok "Use chapter definitions",
   taxLine ok "Apply modified federal tentative minimum",baseLine ok reg,rate ((Alt.taxRateCA y).isSome),
   rate (1991≤y && y<1996),rate (1996≤y && y<2009),rate (2009≤y && y<2011),rate (2011≤y),
   baseLine nr tent.toNat,sumType (fun _ => true),
   sumType (fun i => i.residentPeriod && !i.deferredSuspendedOrCarried),
   sumType (fun i => !i.residentPeriod && !i.deferredSuspendedOrCarried),
   sumType (·.deferredSuspendedOrCarried)]

def tradeReceiptsInP (x : MinimumBasisCA) : List EstimateLine :=
  let t := x.businesses.getD ⟨[],false,0,0⟩
  let a := x.businesses.isSome && Alt.valid t
  let q := a && Alt.qualifies t
  let weighted := fun (test : Alt.IncomeShare → Bool) =>
    let l := t.shares.filter test
    [clause (a && !l.isEmpty) False (Effect.fractionalDollars (Alt.weighted {t with shares:=l}) 1000000)]
  let origin := fun k => weighted (fun row => row.through==k)
  let pass := fun (r : Alt.IncomeShare) => r.through != .direct && r.through != .joint
  [[clause a False (.signedDollars (Alt.change t))],taxLine q "Qualified taxpayer",
   taxLine a "Interest in at least one business",taxLine q "Weighted total below one million",
   weighted (fun _ => true),installmentLine a ((t.shares.map Alt.receipts).sum),
   taxLine a "Weight separate interests",
   weighted (fun r => Alt.choose r == .yearEndProfit),weighted (fun r => Alt.choose r == .yearEndLoss),
   weighted (fun r => Alt.choose r == .capitalOnSale),weighted pass,taxLine (a && t.shares.any pass) "Pass-through entity",
   origin .partnership,origin .sCorporation,origin .regulatedFund,origin .realEstateTrust,origin .mortgageConduit]

def adjustedPIndex (x : MinimumBasisCA) :=
  x.indexChange.bind fun t => if t.year==x.year && t.transmitted.year==t.year then FinancingLaw.applyIndex t else none

def indexAndStockP (x : MinimumBasisCA) : List EstimateLine :=
  let h := x.family
  let f := phaseGroup h
  let old := FinancingLaw.startingP h
  let a := x.year≥1998
  let spike := adjustedPIndex x
  let filing := annualBasisCA x
  let joint := h==.joint || h==.survivor
  let single := h==.unmarried
  let m := !joint && !single
  let number := fun (b : Bool) => baseLine (a && b) old.1
  let start := fun (b : Bool) => baseLine (a && b) old.2
  let newer := x.year≥1999
  let (b,c,early) := spike.getD (0,0,false)
  let indexed := x.year==2025
  let (standard,phase) := California.amtParams f
  let e := x.stateOption.bind FinancingLaw.exerciseMinimum
  let sameYear := x.stateOption.any fun o => o.sameYearAsInclusion && o.qualifiesForRecognizedLoss422c2
  [number true ++ baseLine filing.isSome ((filing.map (·.exemptionAfterLimits)).getD 0),
   number joint,number (h==.joint),number (h==.survivor),number single,
   taxLine (a && single) "Unmarried",taxLine (a && single) "Outside survivor class",
   number m,number (h==.marriedSeparate),number (h==.estateOrTrust),
   start true,start joint,start single,start m,
   taxLine newer "Index both amounts annually",quarterDate newer ⟨x.year,8,1⟩ ++ taxLine (spike.isSome && early) "Timely CPI delivery",
   taxLine newer "FTB computes and applies factor",
   [clause spike.isSome False (.rate (10000+((x.indexChange.map (·.allItemsCaliforniaJuneToJuneChangeBps)).getD 0)).toNat 10000)],
   baseLine spike.isSome b ++ baseLine spike.isSome c ++ baseLine indexed standard.toNat ++ baseLine indexed phase.toNat ++
     missingEstimate (indexed && spike.isSome && (standard.toNat != b || phase.toNat != c)) "Check prior CPI series against Schedule P",
   taxLine true "Disallow standard deduction for AMT",taxLine e.isSome "State-qualified option",
   baseLine e.isSome ((e.map (·.1)).getD 0),taxLine (e.isSome && sameYear) "Apply 422(c)(2) limitation",
   baseLine e.isSome ((e.map (·.2)).getD 0),taxLine true "Exclude section 57(a)(5) preference",
   taxLine true "No section 59(a) foreign tax credit"]

def personal17062 (x : MinimumBasisCA) :=
  List.flatten [taxAndWhereEarned x,tradeReceiptsInP x,indexAndStockP x]

def statePExample (allowance : Nat) : MinimumBasisCA :=
  ⟨2025,.joint,160000,some (Alt.personalSample allowance).state,none,none,none,6696,0,none,none⟩

def returnPExample (allowance : Nat) :=
  (Alt.businessReturn (Alt.personalSample allowance)).toOption.map fun s =>
    (s.owner.california.source.tmt,s.owner.california.amt)

theorem half_a_cent_at_the_threshold :
    stateMinimumComparison (statePExample 1) = some (443,0) ∧
    stateMinimumComparison (statePExample 0) = some (12343,5647) ∧
    returnPExample 1 = stateMinimumComparison (statePExample 1) ∧
    returnPExample 0 = stateMinimumComparison (statePExample 0) := by decide +kernel

theorem minimum_plus_regular (x : MinimumBasisCA) (t a : Int)
    (answer : stateMinimumComparison x = some (t,a)) :
    ∃ p, annualBasisCA x = some p ∧
      (Alt.anyRegular p.taxBeforeCredits p.lump17560d1Ande1:Int) + a =
        max (Alt.anyRegular p.taxBeforeCredits p.lump17560d1Ande1:Int) t := by
  unfold stateMinimumComparison at answer
  obtain ⟨p,base,tax⟩ := Option.bind_eq_some_iff.mp answer
  simp only [scheduleP,Option.map_eq_some_iff] at tax
  obtain ⟨_,_,eq⟩ := tax
  refine ⟨p,base,?_⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact California.higher_of_two _ _

end TaxLaw.IncomeDeductionsLaw
