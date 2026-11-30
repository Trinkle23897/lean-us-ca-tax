import TaxLaw.ExemptionComponents
import TaxLaw.EmployeeSharesOnReturns

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
deriving instance Repr, ToJson, FromJson for ESOPExit

inductive AssessmentNotice1042
  | price | intent | noPurchase
  deriving Repr, ToJson, FromJson, DecidableEq

structure EmployeePortfolio where
  sale : EmployeeSale
  index : Nat := 0
  -- The ordinary ESOP screen takes filed election and consent as a joint finding.
  -- These fields identify the subdivisions used in reaching the findings.
  employeeOption : Bool := false
  patronageShare : Bool := false
  capitalShare : Bool := false
  excluded954c3 : Nat := 0
  insurance : Bool := false
  controlsIssuer : Bool := false
  issuerControls : Bool := false
  farmersDirect : Bool := false
  exitEvent : ESOPExit
  dispositionGain : Nat
  assetExit : Bool := false
  ownerControls : Bool := false
  notice : Option (AssessmentNotice1042 × California.Date) := none
  deriving Repr, ToJson, FromJson

namespace EmployeePortfolio
def recognitionFloor (x : EmployeePortfolio) : Option (Nat × Nat) := do
  let d ← ExchangeGainLaw.purchases .federal x.sale
  let prior ← d.lowerBy[x.index]?
  return (recaptureESOP x.exitEvent prior (d.denominator*x.dispositionGain),d.denominator)

def lines (x : EmployeePortfolio) : List EstimateLine :=
  let s := x.sale
  let d := ExchangeGainLaw.purchases .federal s
  let course := d.isSome && esop .federal s
  let cost := ExchangeGainLaw.costsOf s
  let farm := farmSale .federal s
  let lim := if farm then 1000000 else 300000
  let consent := s.timelyElectionWithExtensionAndConsent4978and4979A
  let w := s.worker
  let worker := w.any workerOwned
  let buyer := hasBuyer .federal s
  let stock := s.issuerDomestic && (farm || s.employer409lPrivateC) && !s.planDistributionOrEmployeeOptionShares
  let p := s.purchases[x.index]?
  let b := p.any (·.bank581OrInsuranceL)
  let q := p.any (fun f => ExchangeGainLaw.qualifiedUse f==some true)
  let c := cost[x.index]?.getD 0
  let sale := course && c>0
  let exit := x.exitEvent
  let deemed := match exit with | .deemedSale yes => yes | _ => false
  let isReorg := match exit with | .reorganization368 a k => !(a && k) | _ => false
  let death := match exit with | .death => true | _ => false
  let gift := match exit with | .gift => true | _ => false
  let rollover := match exit with | .section1042 => true | _ => false
  let fixed := x.notice.filter (fun u => u.2.valid && (ISO.afterMonths u.2 36).valid)
  let assessment := consent && s.longGain>0 && fixed.isSome
  let date := ISO.afterMonths ((fixed.map Prod.snd).getD s.transferred) 36
  let notified := fun k => assessment && fixed.any (fun u => u.1==k)
  let t := metTest
  [t course,t consent,baseLine (cost.sum>0) cost.sum,t (stock && consent && buyer && s.heldAtLeastThreeYears),
   knownDollars (d.map (·.recognized)) ++ missingEstimate d.isNone "Check sale year, ownership, gain and acquisition dates. Apply later amendments separately.",
   t (stock && buyer && consent && s.heldAtLeastThreeYears),t buyer,t s.plan4975,t (worker || farm),
   t (owns s lim),t (s.minClassPPM≥lim),t (s.valuePPM≥lim),t consent,t consent,t (consent && s.plan4975),
   t (consent && (worker || farm)),taxLine consent "Apply §§4978 and 4979A.",t s.heldAtLeastThreeYears,
   t stock,t stock,t (s.issuerDomestic && s.employer409lPrivateC),t (!s.planDistributionOrEmployeeOptionShares),
   t (s.planDistributionOrEmployeeOptionShares && !x.employeeOption),t (s.planDistributionOrEmployeeOptionShares && x.employeeOption),
   t worker,t (w.any (·.partIofT)),t (w.any (·.employeesAreMemberMajority)),t (w.any (·.membersOwnVoteMajority)),
   t (w.any (·.boardMajorityByMemberOneVote)),t (w.any (·.majorityAllocatedByPatronageOrCapital)),
   t (x.patronageShare && !x.capitalShare),t (x.capitalShare && !x.patronageShare),t (x.patronageShare && x.capitalShare),
   quarterDate course (minus3 s.transferred) ++ quarterDate course (ISO.afterMonths s.transferred 12),
   t q,t (p.any (fun f => f.adjustedPassiveLastYear*4≤f.receiptsLastYear)),t (p.any (fun f => !f.sameIssuerOrParentSubsidiaryGroup)),
   baseLine p.isSome x.excluded954c3,t p.isSome,t (p.any (fun f => f.activeFractionPPM>500000)),
   t b,t (b && !x.insurance),t (b && x.insurance),t p.isSome,t x.issuerControls,t x.controlsIssuer,
   t (x.issuerControls && x.controlsIssuer),taxLine (x.issuerControls || x.controlsIssuer) "Test as one corporation.",
   taxLine p.isSome "Apply §304(c) without counting the taxpayer's tested replacement property.",
   t (p.any (·.domesticNongovernmentSecurity165g2)),t s.ordinarySaleByUnderwriter,t consent,t (!farm && s.inCGross),
   fractionLine sale (c*(d.map (·.delayed)).getD 0) cost.sum,baseLine sale c,baseLine course cost.sum,
   taxLine sale "Ignore the basis reduction for market discount.",
   fractionAtRow sale (x.recognitionFloor.getD (0,1)),t deemed,t x.assetExit,t x.ownerControls,
   taxLine (sale && deemed) "Treat the issuer's asset disposition as the shareholder's disposition.",
   t (isReorg || death || gift || rollover),t isReorg,t death,t gift,t rollover,t (consent && s.longGain>0),
   quarterDate assessment date,t (notified .price),t (notified .intent),t (notified .noPurchase),
   taxLine assessment "May assess through the extended period despite a bar to assessment.",
   t farm,t farm,t s.domesticRefinerOrProcessorFarmerMarketingCoop,t (s.productsFromCoopOrFarmersPriorYearPPM>500000),
   t (farm && x.farmersDirect),t (farm && !x.farmersDirect),t s.domesticRefinerOrProcessorFarmerMarketingCoop,
   t farm,t farm,t (farmPath .federal s),t (farm && stock),taxLine farm "Disapply (c)(2)(D) and (c)(7)."]
end EmployeePortfolio

def stockAfterESOP (exitEvent : ESOPExit) : EmployeePortfolio :=
  { sale:=ExchangeGainLaw.toPlan, exitEvent, dispositionGain:=50000, notice:=some (.price,⟨2026,4,15⟩) }

theorem pro_rata_replacement_recapture :
    (stockAfterESOP .sale).recognitionFloor=some (42000*250000,250000) ∧
    (stockAfterESOP .gift).recognitionFloor=some (0,250000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
