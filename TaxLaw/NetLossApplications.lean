import TaxLaw.ExemptionComponents
import TaxLaw.LossTimeline

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open CarryLaw (Preparation BackFile Bases TaxItem)

structure NetLossFacts where
  returnBasis : Bases
  losingYear : BackFile
  individual : Preparation
  corporate : Option CarryLaw.EntityOrigin := none
  classify : TaxItem := .other true
  successor381 : Bool := false
  change382 : Bool := false
  deriving Repr, ToJson, FromJson

def origin172 (x : NetLossFacts) :=
  (x.corporate.map CarryLaw.corporateOrigin).getD (CarryLaw.formLoss x.individual).ordinaryNOL

def back172 (x : NetLossFacts) : BackFile :=
  {x.losingYear with loss := {x.losingYear.loss with overall:=origin172 x}}

def remains172 (x : NetLossFacts) :=
  (CarryLaw.taken (back172 x)).map (fun years => origin172 x-(years.map (·.amount)).sum)

def rows172 (x : NetLossFacts) : List EstimateLine :=
  let b := x.returnBasis
  let base := CarryLaw.forVintage b
  let r := CarryLaw.deduct b
  let amt := r.map (·.claim)
  let total := origin172 x
  let back := back172 x
  let e := back.loss
  let w := CarryLaw.choose e
  let v := CarryLaw.opening e
  let used := CarryLaw.taken back
  let events := used.getD []
  let ab := (v.map (·.back)).getD ⟨0,0,0,0⟩
  let farm := min total e.farmingOnly
  let covid := Loss.covidWindow e.year
  let reit := e.category== .reit
  let insurance := b.category== .nonLife
  let nonlife := e.category== .nonLife
  let after := r.isSome && b.year>2020 && !insurance
  let f := x.individual
  let loss := CarryLaw.formLoss f
  let owner := x.corporate.isNone
  let sold := match x.classify with | .sold u d g _ => (u && d,u && g) | _ => (false,false)
  let t := metTest
  let y := baseLine after
  let q := baseLine owner
  [knownDollars amt,baseLine (r.isSome && b.year≤2020) (amt.getD 0),y (amt.getD 0),
   y b.before2018Available,y (amt.getD 0-b.before2018Available),y b.since2018Available,
   y (Corp.eighty (base-b.before2018Available)),y base,y b.before2018Available,knownDollars amt,
   numbers v.isSome ab.years,baseLine v.isSome (ab.regular+ab.farm),knownDollars (remains172 x),
   numbers (e.year<2018) (e.year+20),taxLine (!nonlife && e.year≥2018) "No expiration.",
   baseLine (ab.farm>0) ab.farm,baseLine (total>0) farm,baseLine (total>0) e.farmingOnly,
   baseLine (total>0) total,taxLine (farm>0) "Use nonfarm portion before farm loss.",
   t (farm>0 && w==some .all),t nonlife,numbers (nonlife && ab.years==2) 2,
   numbers nonlife (e.year+20),t covid,numbers (covid && ab.years==5) 5,
   taxLine covid "Special five-year period replaces ordinary carryback.",
   t (covid && (reit || back.targets.any (·.reitYear))),t (covid && reit),
   t (covid && back.targets.any (·.reitYear)),t reit,t (events.any (·.oldOperationsLoss)),
   t (events.any (·.deemed965n)),t (w==some .skip965),
   numbers (e.year==2018 || e.year==2019) (Loss.deadlineYear e.year),
   baseLine used.isSome (events.map (·.amount)).sum ++ knownDollars (remains172 x) ++
     missingEstimate used.isNone "Supply all eligible prior years in order and the applicable law.",
   signedLine r.isSome b.modifiedForThisVintage,knownDollars (r.map (·.modifiedIncomeForUse)),
   fractionLine after (base-b.before2018Available) 5,
   taxLine (w==some .all) "Waiver binds for this loss year.",baseLine true total,
   baseLine true total,q loss.oldDeductionsReversed,t owner,q loss.disallowedCapital,q loss.gainExclusionReversed,
   q f.personalOrInLieuDeducted,q loss.excessNonbusinessExpenses,t (sold.1 || sold.2),
   t sold.1,t sold.2,t (CarryLaw.operating x.classify),
   q (loss.oldDeductionsReversed+loss.gainExclusionReversed+f.personalOrInLieuDeducted),
   t (x.classify== .casualtyOrTheft165c2or3),t (x.classify== .selfEmployed404),
   knownDollars (x.corporate.map (·.section243and245Without246bLimit)),
   t (reit || b.category== .reit),baseLine reit total,
   signedLine (b.category== .reit) b.modifiedForThisVintage,baseLine (b.category== .reit) base,
   taxLine true "Paragraph (d)(7) repealed.",q f.deduction199AOr250Included,
   taxLine x.corporate.isSome "Compute without §250.",t b.otherYearLawAndAcquisitionLimitsChecked,
   t insurance,baseLine (insurance && r.isSome) (amt.getD 0),
   baseLine insurance b.modifiedForThisVintage.toNat,taxLine x.successor381 "Apply §381.",
   taxLine x.change382 "Apply §382 limitation."]

def operatingLossExample : NetLossFacts :=
  {returnBasis:=CarryLaw.usualLimits,losingYear:=CarryLaw.olderFarmer,
   individual:=⟨Loss.simpleOrigin 36000 (-106000) 15750 500,0,0⟩}

theorem loss_recalculated_before_back_application :
    origin172 operatingLossExample=70000 ∧ remains172 operatingLossExample=some 25000 ∧
    remains172 {operatingLossExample with losingYear:={CarryLaw.olderFarmer with targets:=[]}}=none :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
