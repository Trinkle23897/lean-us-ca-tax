import TaxLaw.BusinessIncomeByPeriod
import TaxLaw.GroupExamples
import TaxLaw.FarmCases

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Growers

/-- Cooperative book in cents; patron return in dollars. A notice
    replaces the externally certified amount for a single issuer. -/
structure CooperativeIssuer where
  book : Exchange
  paymentNotice : Notice
  importedBasisCents : Nat := 0
  entryValueCents : Nat := 0
  valueOnExport : Option Nat := none
  shipment : Option Sale := none
  affiliatedGroup : Option Chain := none
  partnershipWhollyOwnedAllYear : Bool := false
  deriving Repr, ToJson, FromJson

def cooperativeExample : CooperativeIssuer :=
  {book:=Growers.corn 300000 1200000 108000,paymentNotice:=Growers.award 9000 1080}

structure Business199 where
  owner : AnnualBusiness
  column : Nat := 0
  issuer : Option CooperativeIssuer := none
  passThrough : Bool := false
  shareBP : Nat := 0
  puertoRicoAllTaxable : Bool := false
  nonrecognitionAsset : Bool := false
  post2026COLABP : Option Nat := none
  deriving Repr, ToJson, FromJson

def verifiedAward (v : CooperativeIssuer) (y : Nat) : Option Nat := do
  let _ ← (distribute v.book).toOption
  let t := v.paymentNotice
  if !calendar t then none
  else if t.paymentReceived.year != y then some 0
  else if commonYear t != some y then none
  else some (designated v.book t)

def withNotifiedAward (x : Business199) : AnnualBusiness :=
  let s := x.owner
  match x.issuer with
  | none => s
  | some c =>
    let n := verifiedAward c s.year.year
    let b := s.facts.data
    let data := {b with cooperativeDPADNotified:=n.getD 0,
                        qualifiedAmountsReconciled:=b.qualifiedAmountsReconciled && n.isSome}
    {s with facts:={s.facts with data:=data}}

def producerRows (x : Business199) : List EstimateLine :=
  let c := x.issuer.getD cooperativeExample
  let p := c.book
  let u := p.source
  let v := (Growers.distribute p).toOption
  let t := c.paymentNotice
  let owner := withNotifiedAward x
  let eligible := x.issuer.isSome && v.isSome
  let amount := fun (f : Balance → Nat) => installmentLine eligible ((v.map f).getD 0)
  let money := installmentLine eligible
  let test := fun (z : Bool) => metTest (eligible && z)
  let seller := p.cooperative
  let award := verifiedAward c owner.year.year
  let allowed := owner.allowed false
  let recipient := eligible && award.isSome && Growers.eligible t.payee
  let apportioned := c.affiliatedGroup.bind (fun g => (calculateGroup g).toOption)
  let grouped := eligible && apportioned.isSome
  let wages := (u.salaries.map payroll).sum
  let g := productionNet u
  let ti := (income p.unrelatedBusiness511 u).toNat
  let shipped := c.shipment
  let importedCost := imported c.importedBasisCents c.entryValueCents c.valueOnExport
  let oil := eligible && u.oilQPAI>0
  [amount (·.authorized),money g,money ti,money ((wages+1)/2),money wages,money ti,
   baseLine recipient (award.getD 0),baseLine recipient t.deductionAttributable,
   baseLine (recipient && within t.yearCoop t.mail) t.writtenAllocation,
   baseLine (recipient && allowed.isSome) (allowed.getD (0,0)).2,amount (·.leftUnder1382),
   test (Growers.eligible t.payee),test (t.payee== .nonCorporate),
   test (t.payee== .specifiedOrdinary || t.payee== .specified521),
   baseLine recipient (qualifying p t),baseLine eligible (described t.kind),
   test (specified seller),baseLine recipient t.qualifiedPortionOfPayment,
   test eligible,money g,money u.domesticReceipts,money (u.allocatedGoods+u.allocatedOther),
   money u.allocatedGoods,money u.allocatedOther,taxLine eligible "Allocate expenses to gross receipts.",
   money importedCost,installmentLine (eligible && c.valueOnExport.isSome) (importedCost-c.importedBasisCents),
   installmentLine (eligible && shipped.isSome) ((shipped.map (gross seller)).getD 0),
   test (shipped.any fun a => barred (related a.under52Ignoring1563b a.under414mOrO) a.disposal),
   test (shipped.any fun a => related a.under52Ignoring1563b a.under414mOrO),test eligible,
   test (specified seller),test seller.producesAgriculturalOrHorticultural,
   test seller.marketsAgriculturalOrHorticultural,
   test (shipped.any fun a => a.marketedForPatron && attributable seller a),
   baseLine grouped ((apportioned.map (·.groupAllowance)).getD 0),
   test (grouped && c.partnershipWhollyOwnedAllYear),test grouped,rateAtRow grouped 50 100,
   taxLine grouped "Omit §1504(b)(2),(4).",numbers grouped ((apportioned.map (·.commonDenominator)).getD 0),
   test x.passThrough,test (shipped.any (·.actualBusiness)),test p.unrelatedBusiness511,
   installmentLine oil ((3*min u.oilQPAI (min g ti)+50)/100),money u.oilQPAI,money g,money ti,
   test oil,taxLine eligible "Apply cooperative and oil regulations."]

theorem notice_is_year_specific :
    verifiedAward cooperativeExample 2025=some 1080 ∧
    verifiedAward cooperativeExample 2026=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
