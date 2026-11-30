import TaxLaw.ForeignSitusAtDeath

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Succession

/-- Estate of a nonresident noncitizen. Values of former-owner
shares retained under §§2035–38 enter the observed stockholding.
Covered shares must already be in the worldwide, non-US asset total. -/
structure ForeignEstateReturn where
  death : Date
  nonresidentNoncitizen : Bool
  allAssets : List BorderAsset
  decree : Option PresidentialAction := none
  former : Option Former := none
  foreignTaxPaidCents : Nat := 0
  coveredPropertyAlsoTaxedAbroad : Nat := 0
  totalTaxedThere : Nat := 0
  burdenShift : Bool := false
  longTermResident : Bool := false
  service : Service := .ordinary
  optOut : Bool := false
  giftsUnder2511 : List PastGift := []
  claim : ExpenseNA
  bequests : List DedicationTerms := []
  credit : CreditNA := .usual
  earlier2505Cents : Nat := 0
  approved2012and13Cents : Nat := 0
  deriving Repr, ToJson, FromJson

structure EstateNAResult where
  worldwide : Nat
  here : Nat
  addition : Nat
  deduction : Nat
  taxable : Nat
  usualTax : Nat
  rawCents : Nat
  primaryCredit : Nat
  foreignProrated : Nat
  foreignLimit : Nat
  dueCents : Nat
  deriving Repr, ToJson

namespace ForeignEstateReturn
def serviceRate (x : ForeignEstateReturn) := eligibleDeath false x.optOut x.service
def priorGifts (x : ForeignEstateReturn) := (x.giftsUnder2511.map addBackGift).sum
def special (x : ForeignEstateReturn) :=
  x.former.any (fun f=>f.section877bInDeathYear && f.exited.valid && f.exited.stamp<20080617 &&
    f.exited.stamp≤x.death.stamp && x.death.year≤f.exited.year+10)
def charitable (p : DedicationTerms) :=
  let k := p.who.kind
  if k== .publicBody || ((k== .corporation || k== .lodge || k== .trustOrFund) && p.who.domesticOrPlaceRequirementMet)
  then p.deduction false else 0
def deductions (x : ForeignEstateReturn) : ExpenseNA :=
  { x.claim with
    permittedCharityAndCharitableClaims:=x.claim.permittedCharityAndCharitableClaims+(x.bequests.map charitable).sum }
def bill (x : ForeignEstateReturn) : Option EstateNAResult := do
  guard (x.death.valid && x.death.year≥2013 && x.nonresidentNoncitizen &&
    x.decree.all (fun a=>a.findings.death==x.death && !a.governs) &&
    x.allAssets.all (fun a=>a.death==x.death) &&
    x.giftsUnder2511.all (fun g=>giftEstablished g && g.year≤x.death.year))
  let here := (← x.allAssets.mapM BorderAsset.included).sum
  let world := (x.allAssets.map (·.interest)).sum
  let claim := x.deductions
  let extra := if x.special then (x.former.map additionalUS).getD 0 else 0
  guard (world>0 && here+extra≤world && claim.maritalUS≤here && claim.stateTaxedPropertyHere≤here &&
    x.coveredPropertyAlsoTaxedAbroad≤min extra x.totalTaxedThere &&
    x.former.all (fun f=>!f.section877bInDeathYear || (x.special && f.worldwideAssets>0 &&
      f.usAssets≤f.worldwideAssets && f.actualForeignShares≤world-here)))
  let norm := here-removalNA claim here world
  let ordinary := nonresidentTax norm x.priorGifts x.serviceRate
  let deduct := removalNA claim (here+extra) world
  let taxable := here+extra-deduct
  let raw := if x.special then Wealth.tentativeCents taxable else ordinary
  let primary := if x.special then min raw 1300000 else allowanceNA x.credit here world x.earlier2505Cents raw
  let prorated := DRD.ratio x.coveredPropertyAlsoTaxedAbroad x.totalTaxedThere x.foreignTaxPaidCents
  let limit := DRD.ratio x.coveredPropertyAlsoTaxedAbroad extra (raw-ordinary)
  return ⟨world,here,extra,deduct,taxable,ordinary,raw,primary,prorated,limit,
    raw-primary-min prorated limit-x.approved2012and13Cents⟩
def cents (x : ForeignEstateReturn) (f : EstateNAResult → Nat) :=
  installmentLine x.bill.isSome ((x.bill.map f).getD 0) ++
  missingEstimate x.bill.isNone "Confirm identity, dates, treaty, situs, §2108 and applicable rate schedule."
def imposed (x : ForeignEstateReturn) : List EstimateLine :=
  let eligible := x.nonresidentNoncitizen && !x.special && !x.decree.any PresidentialAction.governs
  let prior := x.priorGifts
  [metTest eligible ++ x.cents (·.dueCents),x.cents (·.usualTax),
   x.cents (fun b=>taxAt x.serviceRate (b.taxable+prior)),knownDollars (x.bill.map (·.taxable)),
   baseLine eligible prior,installmentLine eligible (taxAt x.serviceRate prior),baseLine true prior,
   numbers eligible 2001]
def credits (x : ForeignEstateReturn) : List EstimateLine :=
  let exception := match x.credit with | .citizen2209=>true | _=>false
  let treaty := match x.credit with | .proportionalUnderTreaty _=>true | _=>false
  let total := x.cents (fun b=>maximumNA x.credit b.here b.worldwide)
  [installmentLine true x.approved2012and13Cents,baseLine (!treaty && !exception) 13000,
   metTest exception,baseLine exception 13000,x.cents (fun b=>DRD.ratio b.here b.worldwide 4680000),
   metTest treaty ++ total,installmentLine true x.earlier2505Cents,x.cents (·.primaryCredit),
   taxLine true "Substitute §2102(b) credit for §2010 in §§2012–13."]
def offsets (x : ForeignEstateReturn) : List EstimateLine :=
  let q := x.deductions
  let all := q.worldwideReported
  let part := fun (ok : DedicationTerms → Bool)=>
    baseLine all ((x.bequests.filter ok).map charitable).sum
  [knownDollars (x.bill.map (·.taxable)),
   knownDollars (x.bill.map fun b=>if all then DRD.ratio (b.here+b.addition) b.worldwide q.generalWorldwide else 0),
   baseLine all q.permittedCharityAndCharitableClaims,part (fun p=>p.who.kind== .publicBody),
   part (fun p=>p.who.kind== .corporation),part (fun p=>p.who.kind== .trustOrFund || p.who.kind== .lodge),
   part (·.appointment2041),baseLine all (x.bequests.map (·.burden)).sum,baseLine all (x.bequests.map (·.transferredAndIncluded)).sum,
   part (·.dividedWithNoncharity),numbers all 2032,numbers all 2055,numbers all 7871,
   baseLine true q.maritalUS,knownDollars (x.bill.map fun b=>DRD.ratio q.stateTaxedPropertyHere (b.here+b.addition) q.deathTaxPaidToStates),
   metTest (!all)]
def exitRows (x : ForeignEstateReturn) : List EstimateLine :=
  let a := fun (f : Former → Bool)=>metTest (x.special && x.former.any f)
  let c := x.cents
  [metTest x.special ++ c (·.dueCents),knownDollars (x.bill.map (·.taxable)),
   a (fun f=>f.votesActualBP≥1000),a (fun f=>f.votesWithConstructiveBP>5000 || f.valueWithConstructiveBP>5000),
   a (fun f=>f.votesWithConstructiveBP>5000),a (fun f=>f.valueWithConstructiveBP>5000),
   knownDollars (x.bill.map (·.addition)),baseLine x.special 13000,c (·.primaryCredit),
   installmentLine x.special x.foreignTaxPaidCents,c (fun b=>min b.foreignProrated b.foreignLimit),
   c (·.foreignProrated),c (·.foreignLimit),c (·.rawCents),c (·.usualTax),
   rateAtRow (x.bill.any fun b=>b.addition>0) x.coveredPropertyAlsoTaxedAbroad ((x.bill.map (·.addition)).getD 0),
   installmentLine x.special x.approved2012and13Cents,taxLine x.burdenShift "Executor bears burden of proof.",
   numbers x.longTermResident 877]
end ForeignEstateReturn

def overseasShares (year : Nat) (disclosed : Bool) : ForeignEstateReturn :=
  { death:=(passiveShare year).death,nonresidentNoncitizen:=true,
    allAssets:=[passiveShare year,{passiveShare year with situs:= .shares false}],
    claim:=⟨disclosed,100000,0,0,0,0⟩ }

def expatriatedShares : ForeignEstateReturn :=
  { overseasShares 2014 false with
    former:=some ⟨⟨2007,1,1⟩,true,1000,5000,5001,1000000,30,100⟩,
    foreignTaxPaidCents:=10000000,coveredPropertyAlsoTaxedAbroad:=300000,totalTaxedThere:=1000000 }

set_option maxRecDepth 6000 in
theorem disclosure_and_stock_credits :
    (overseasShares 2025 false).bill.map (·.dueCents)=some 33280000 ∧
    (overseasShares 2025 true).bill.map (·.dueCents)=some 31330000 ∧
    expatriatedShares.bill.map (·.addition)=some 300000 ∧
    expatriatedShares.bill.map (·.dueCents)=some 42280000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
