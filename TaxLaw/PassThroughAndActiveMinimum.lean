import TaxLaw.ProducerIncomeAndNotice

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def column199 (p : Business199) (s : AnnualBusiness) :=
  (s.facts.data.columns[p.column]?).getD ⟨[],none,0,0⟩

def phase199 (p : Business199) (s : AnnualBusiness) : List EstimateLine :=
  let z := s.sheet
  let d := s.allowed false
  let ok := d.isSome && !s.facts.corporation
  let col := column199 p s
  let v := z.allocation[p.column]?
  let valid := ok && v.isSome
  let c := v.getD ⟨⟨[],0,0,0,0⟩,0,0,0,0,0,0⟩
  let w := c.w2Used
  let u := c.basisUsed
  let wage := (Priority.laborLimit w u).toNat
  let tentative := QBI.fifth c.positiveAfterLoss
  let cap := (s.year.start s.facts.filing).toNat
  let width := (s.year.band s.facts.filing).toNat
  let gap := z.before-cap
  let phase := valid && gap>0 && gap<width
  let prop := col.businesses.flatMap QBI.Unit.assets
  let total := baseLine ok
  let money := baseLine valid
  let t := fun b => metTest (valid && b)
  let dates := fun (f : QBI.Asset → Nat) => numbers (valid && !prop.isEmpty)
     ((prop.head?.map f).getD 0)
  [knownDollars (d.map Prod.fst) ++ missingEstimate d.isNone "Check allocations and evidence of participation.",
   total (z.business+z.reitAndPTP.component),total z.incomeCap,total z.before,total z.netCapital,metTest ok,
   total (z.business+z.reitAndPTP.component),total z.business,total z.reitAndPTP.component,
   money c.afterWageAndProperty,money tentative,money wage,fractionLine valid w 2,
   fractionLine valid (10*w+u) 40,t (gap==0),metTest (phase && wage<tentative),metTest phase,
   t (wage<tentative),baseLine phase c.afterWageAndProperty,baseLine phase (tentative-c.afterWageAndProperty),
   baseLine phase gap,total width,money (tentative-wage),money tentative,money wage,
   money w,money w,t (col.businesses.any (fun b => b.daysAfterExtendedDeadline>60)),
   taxLine (valid && p.passThrough) "Apply successor wage attribution.",
   money u,money u,t (prop.any (·.availableHeldAtClose)),t (prop.any (·.businessUseThisYear)),
   t (prop.any s.alive),dates (fun a => max (ISO.afterMonths a.placed 120).stamp
     (10000*a.lastFull168YearExcludingADS+1231)),dates (fun a => (ISO.afterMonths a.placed 120).stamp),
   dates (fun a => 10000*a.lastFull168YearExcludingADS+1231),
   money c.afterServiceExclusion.reduction,fractionLine valid (9*col.patronIncome) 100,
   fractionLine valid col.patronWages 2]

def items199 (p : Business199) (s : AnnualBusiness) : List EstimateLine :=
  let c := column199 p s
  let z := s.sheet
  let data := s.facts.data
  let ok := !s.facts.corporation && (s.allowed false).isSome
  let items := c.businesses.flatMap QBI.Unit.income
  let net := s.earnings c
  let ss := c.businesses.any QBI.service
  let gap := z.before-(s.year.start s.facts.filing).toNat
  let width := (s.year.band s.facts.filing).toNat
  let kept := ss && gap<width
  let w := rateAtRow (ok && kept) (width-gap) width
  let t := fun b => metTest (ok && b)
  let k := fun tag => signedLine (ok && items.any (fun a => a.kind==tag))
     (((items.filter (fun a => a.kind==tag)).map (·.value)).sum)
  let chosen := signedLine (ok && !c.businesses.isEmpty) net.allowedIncome
  let money := baseLine ok
  let threshold := money (s.year.start s.facts.filing).toNat
  let reit := money z.reitAndPTP.dividends
  let pass := ok && p.passThrough
  let prior := if s.facts.filing== .mfj then 315000 else 157500
  let hasCapital := data.realty.any (·.isCapitalOrQualifiedDividend)
  [chosen,chosen,money z.businessLossForward,metTest ok,chosen,t (items.any (·.connected)),
   t (items.any (·.takenIntoTaxableIncome)),
   t (items.any (fun a => !QBI.includible (s.adjustedItem a).kind)),k .capital,k .dividend,k .otherInterest,
   k .excluded954CD,k .notional,k .otherAnnuity,k .attachedToExclusion,
   t (items.any (fun a => [QBI.Item.reasonablePay,.guaranteedServices,.regulated707aServices,
      .deductibleTip224].contains a.kind)),
   k .reasonablePay,k .guaranteedServices,k .regulated707aServices,k .deductibleTip224,
   t (!c.businesses.isEmpty),t (c.businesses.any (fun a => !QBI.rejected a && (!QBI.service a || kept))),
   t ss,t (c.businesses.any (·.employee)),t ss,t (c.businesses.any fun a =>
      QBI.service a && a.field != .investment && a.field != .tradeOrDeal),
   t (c.businesses.any (fun a => QBI.service a && (a.field== .investment || a.field== .tradeOrDeal))),
   t kept,t kept,w,w,money gap,money width,
   metTest ok,money z.before,money prior,threshold,money prior,money ((s.year.start s.facts.filing).toNat-prior),
   threshold,reit,t hasCapital,t hasCapital,
   signedLine ok (z.reitAndPTP.ptpOrdinary+z.reitAndPTP.ptpAfterServiceExclusion),
   signedLine ok ((data.partnerships.filter (·.publiclyTradedNotCorporate)).flatMap (·.items)
      |>.map (fun a => QBI.includeAmount (s.adjustedItem a)) |>.sum),
   signedLine ok ((data.partnerships.filter (·.publiclyTradedNotCorporate)).map (·.disposition751aNet) |>.sum),
   t pass,taxLine pass "Determine deduction at holder.",signedLine pass net.allowedIncome,
   baseLine pass net.wages ++ baseLine pass net.capital,rateAtRow pass p.shareBP 10000,
   taxLine pass "Apportion wages and basis under §199 rules.",t p.puertoRicoAllTaxable,
   taxLine (ok && p.puertoRicoAllTaxable) "Ignore §3401(a)(8) for wages.",chosen,
   taxLine ok "Chapter 1 deduction only.",metTest ok,taxLine ok "Apply allocation regulations.",
   taxLine pass "Test each tier of owners."]

def indexedFive199 (n bps : Nat) := n + 5*((n*bps+25000)/50000)

def rows199 (p : Business199) : List EstimateLine :=
  let s := withNotifiedAward p
  let ok := (s.allowed false).isSome && !s.facts.corporation
  let active := ok && s.participationComplete && Priority.eligibleFloor s.year s.activeQBI
  let y := p.post2026COLABP.isSome
  let inc := p.post2026COLABP.getD 0
  phase199 p s ++ items199 p s ++ producerRows p ++
  [metTest p.nonrecognitionAsset,taxLine p.nonrecognitionAsset "Test related-party useful life.",
   taxLine p.nonrecognitionAsset "Use exchange or conversion UBIA rules.",
   baseLine active s.sheet.underA,baseLine active s.beforeFloor,baseLine active 400,
   metTest active,signedLine (ok && s.year== .y26 && s.participationComplete) s.activeQBI,
   metTest (ok && s.units.any s.material),metTest y,baseLine y 400 ++ baseLine y 1000,
   rateAtRow y inc 10000,baseLine y (indexedFive199 400 inc) ++ baseLine y (indexedFive199 1000 inc)]

def activeOwner199 : Business199 := {owner:=completeAccount 700}

theorem income_rows_aligned (x : NetLossFacts) (p : Business199) :
    (rows172 x).length=69 ∧ (rows199 p).length=162 := ⟨rfl,rfl⟩

end TaxLaw.IncomeDeductionsLaw
