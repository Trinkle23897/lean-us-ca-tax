import TaxLaw.LossesAgainstRisk
import TaxLaw.PassiveRules
import TaxLaw.ClassifyingPassiveIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Passive

deriving instance Repr, ToJson, FromJson, DecidableEq for Passive.Owner

/-- One classified activity plus other already classified items of the same
    non-PTP pool or the same PTP. Net is before using former losses. The
    disposition, if given, is an independent use of §469(g) and (j). -/
structure ActivityLimit where
  owner : Passive.Owner := .person
  work : Work := Passive.work 0 0
  joint : Bool := false
  head : Profession := noProfession
  spouse : Profession := noProfession
  participatingOwnersBP : Nat := 0
  corporateRealtyGross : Nat := 0
  corporateGross : Nat := 0
  companyStaff : Staff := ⟨false,false,false,0,0,0,false,false⟩
  activeCorporateNet : Int := 0
  activeCorporateRegularTaxAvailable : Nat := 0
  lowestIncludingSpouseBP : Nat := 10000
  ownerOrSpouseDecisionsThroughout : Bool := true
  activeExceptionByReg : Bool := false
  estateWithinTwoYearsPriorActive : Bool := false
  survivingAllowanceUsed : Nat := 0
  combineRentalRealty : Bool := false
  rented : Bool := true
  rentalTerms : Use := rent 225
  realty : Bool := true
  kind : IncomeType := .ordinary
  ordinaryCourse : Bool := true
  investedWorkingCapital : Bool := false
  dividends : Nat := 0
  received243or245 : Nat := 0
  current : Int := 0
  recharacterizedGain : Nat := 0
  earlierLoss : Nat := 0
  earlierCredit : Nat := 0
  formerTaxAfterLoss : Nat := 0
  wasPassive : Bool := false
  ceasedTaxpayerClass : Bool := false
  others : List PassiveItem := []
  oil : Option BarrierLaw.WorkingInterest := none
  ptp : Bool := false
  credits : Claims := ⟨.ordinary,0,0,0,0,0,0,0,0,0⟩
  singleOrdinaryTaxVerified : Bool := false
  disposition : Option Exit := none
  deriving Repr, ToJson, FromJson

def exitLossDetails (e : Exit) : List Finding :=
  let sale := match e.mode with | .taxable recognized _ _ => recognized | _ => false
  let payment := match e.mode with | .installment .. => true | _ => false
  let successor := match e.mode with | .death b => some b | _ => none
  let death := successor.isSome
  let t := transfer false e
  let ok := t.isSome
  let v := t.getD ⟨0,0,0,0,0,0⟩
  [instructionIf e.passiveNowOrEarlier "Consider complete disposition.",
   instructionIf sale "All gain or loss recognized.",
   amountIf ok e.currentPlusCarriedLoss,
   balanceIf ok e.otherPassiveNet,
   amountIf ok v.nonpassiveExcess,
   instructionIf (sale && !ok) "Require complete disposition and unrelated purchaser or later qualifying transfer.",
   amountIf ok e.priorIncomeRequiredByAntiavoidance,
   instructionIf death "Death transfer.",
   amountIf (ok && death) (v.nonpassiveExcess + v.inPassiveNetting),
   optionalAmount successor,
   amountIf death e.adjustedBasisBeforeTransfer,
   amountIf (ok && death) v.neverDeductLoss,
   amountIf (ok && payment) v.deferredForLaterInstallments ++ reviewIf (payment && !ok) "Check whole-interest sale, annual gain and remaining gross profit."]

def classAndService : Owner → Bool × Bool
  | .company close _ service => (close, service)
  | _ => (false, false)

def selectedRentalClaimant (x : ActivityLimit) : Claimant :=
  if x.ptp then .notEligible else
  match x.owner with
  | .person => x.credits.filer
  | .estateOrTrust => estate x.estateWithinTwoYearsPriorActive x.estateWithinTwoYearsPriorActive x.survivingAllowanceUsed
  | _ => .notEligible

def classifyActivityLimit (x : ActivityLimit) : Passive.Activity :=
  let (close, service) := classAndService x.owner
  let person := x.owner == .person || x.owner == .estateOrTrust
  let material := if person then participates x.work else
    corporateParticipation close service x.participatingOwnersBP x.companyStaff
  let pro := if person then professional false x.joint x.head x.spouse else
    corporateRealty false close x.corporateRealtyGross x.corporateGross
  let oil := x.oil.any (fun well => (BarrierLaw.overridden well).1)
  ⟨x.owner,true,x.rented,x.rentalTerms,x.realty,material,pro,oil,x.kind,x.ordinaryCourse,
   x.investedWorkingCapital,x.current,x.recharacterizedGain,.other,none⟩

def passiveAllowanceRules (x : ActivityLimit) : List Finding :=
  let rule := instructionIf true
  let (close,service) := classAndService x.owner
  let personal := x.owner == .person || x.owner == .estateOrTrust
  let activity := classifyActivityLimit x
  let pro := activity.propertyBusinessUS
  let oil := x.oil.getD ⟨false,false,0,0,0⟩
  let use := covered false false activity && (x.owner != .regulatedQualifiedPTPOnly || x.ptp)
  let passive := use && !outside469 false activity
  let formerUse := !passive && x.wasPassive && (use || x.ceasedTaxpayerClass)
  let f := former x.current x.earlierLoss x.formerTaxAfterLoss x.earlierCredit
  let adjusted := if passive then x.current - x.earlierLoss else x.current
  let z := classified false { activity with netAfterPrior := adjusted }
  let netHere := if formerUse then -(f.previousLossPassive : Int) else z.passiveNet
  let claimant := selectedRentalClaimant x
  let special := personal && passive && !x.ptp && x.realty && personalRental activity &&
    (x.estateWithinTwoYearsPriorActive || active x.lowestIncludingSpouseBP
      x.ownerOrSpouseDecisionsThroughout x.work.limitedPartnershipOnly x.activeExceptionByReg)
  let items := {key := 0, realtyWithActiveAllApplicableYears := special, profitOrLossAfterPrior := netHere} :: x.others
  let magi := x.credits.modifiedIncome
  let p := allocate claimant magi items
  let income := p.result.eligibleRentalNet + p.result.otherNet
  let canOffset := close && !service && !x.ptp
  let companyUse := corporateLossUsed canOffset service x.activeCorporateNet p.result.passiveOnlySuspended
  let denied := p.result.passiveOnlySuspended - companyUse
  let credits := {x.credits with filer := claimant, specialLossOnReturn := p.result.special}
  let noExtra := headLimit claimant == 0 || creditTotal credits <= credits.taxOnPassivePart
  let base := min (creditTotal credits) credits.taxOnPassivePart
  let tested := if noExtra then some (⟨base,0,0,0,creditTotal credits-base,0,0⟩ : Credits)
    else (testCredit ⟨false,credits,x.singleOrdinaryTaxVerified⟩).toOption
  let creditReady := tested.isSome
  let cr := tested.getD ⟨0,0,0,0,0,0,0⟩
  let companyCredit := if canOffset then min x.activeCorporateRegularTaxAvailable cr.suspended else 0
  let pooledCredit := if x.ptp then
    ptpExcessToGroup .housing credits.taxOnPassivePart (credits.olderHousing + credits.housing + credits.rehab)
    else 0
  let deniedCredit := cr.suspended - companyCredit - pooledCredit
  let e := x.disposition.getD (caseExit .gift)
  let t := x.disposition.bind (transfer false)
  let release := t.getD ⟨0,0,0,0,0,0⟩
  let gift := t.isSome && match e.mode with | .gift => true | _ => false
  let trust := t.isSome && match e.mode with | .trustEstateDistribution => true | _ => false
  let saleConfirmed := t.isSome && match e.mode with | .taxable .. => true | _ => false
  [instructionIf use "Apply passive loss and credit limits.",
   amountIf use denied,
   amountIf (use && creditReady) deniedCredit ++ reviewIf (use && !creditReady) "Determine deduction equivalent using actual tax method.",
   instructionIf use "Deny excess for the current year.",
   rule "Taxpayer classes.",
   instructionIf personal "Individual, estate or trust.",
   instructionIf close "Closely held C corporation.",
   instructionIf service "Personal service corporation.",
   amountIf use denied ++ instructionIf use "Carry disallowance into succeeding year for same activities.",
   rule "Classify focused activity.",
   balanceIf use z.passiveNet,
   instructionIf activity.eligibleRentOrTrade "Eligible trade or business.",
   instructionIf (!activity.material) "No material participation.",
   instructionIf (personalRental activity && !(pro && activity.realty)) "Rental passive regardless of participation.",
   instructionIf oil.directOrUnlimited "Working interest without liability limit.",
   amountIf (oil.priorNonpassiveLossHereOrPredecessor && oil.thisYear > 0) (BarrierLaw.overridden oil).2 ++ instructionIf (oil.priorNonpassiveLossHereOrPredecessor && oil.thisYear > 0) "Later income and tax-limited credits outside pool.",
   rule "Apply rental and oil exceptions without materiality test.",
   rule "Include §174 research.",
   rule "As regulations direct.",
   rule "Trade connections.",
   rule "§212 activities.",
   instructionIf pro "Qualifying real property taxpayer.",
   instructionIf pro "Test material participation in rental realty.",
   instructionIf (pro && !x.combineRentalRealty) "Test each interest separately.",
   instructionIf (pro && x.combineRentalRealty) "Aggregate all rental realty without changing limited-partner treatment.",
   instructionIf (meets x.head) "Both personal tests met.",
   ratioIf personal (propertyService x.head) x.head.allServiceMinutes,
   countIf personal (propertyService x.head) ++ instructionIf personal "Strictly more than 45000 qualifying minutes.",
   instructionIf (x.joint && meets x.spouse) "Spouse independently qualifies.",
   rule "Development, redevelopment, construction, reconstruction, acquisition, conversion, rental, operation, management, leasing or brokerage.",
   ratioIf close x.corporateRealtyGross x.corporateGross,
   instructionIf (personal && x.head.eachIncludedEmployerOwnershipBps <= 500) "Omit employee services without more than five percent interest.",
   rule "Determine totals after recharacterization.",
   amountIf use (-income).toNat,
   amountIf use ((items.map (fun s => (-s.profitOrLossAfterPrior).toNat)).sum),
   amountIf use ((items.map (fun s => s.profitOrLossAfterPrior.toNat)).sum),
   amountIf use (creditTotal credits - credits.taxOnPassivePart),
   amountIf use (creditTotal credits),
   rule "Include eligible subpart D credits.",
   rule "Include subpart B except §27.",
   amountIf use credits.taxOnPassivePart,
   rule "Special rules.",
   balanceIf use z.outsidePool,
   rule "Excluded categories.",
   rule "Items outside ordinary course.",
   rule "Interest, dividends, annuities and royalties.",
   rule "Directly allocated expenses.",
   rule "Properly allocable interest.",
   rule "Exclude outside-course gain or loss on disposition.",
   rule "Property producing portfolio items.",
   rule "Investment property.",
   rule "Interest in passive activity itself excepted.",
   instructionIf activity.investmentOfWorkingCapital "Investment of working capital outside ordinary course.",
   instructionIf canOffset "Closed company except personal service.",
   amountIf canOffset companyUse,
   instructionIf canOffset "Do not carry utilized loss forward.",
   amountIf canOffset companyCredit,
   balanceIf canOffset x.activeCorporateNet,
   rule "Exclude passive net.",
   rule "Exclude portfolio items.",
   rule "Exclude §911(d)(2)(A) earned income from passive activity.",
   amountIf use (taxableDividends x.dividends x.received243or245),
   rule "Test former activities.",
   instructionIf formerUse "Prior passive, now active.",
   amountIf formerUse f.useLossHere,
   amountIf formerUse f.useCreditHere,
   amountIf formerUse f.previousLossPassive ++ amountIf formerUse f.previousCreditPassive,
   instructionIf x.ceasedTaxpayerClass "Continue §469 for previously deferred deductions and credits.",
   rule "Former definition.",
   instructionIf (!passive) "Not passive now.",
   instructionIf x.wasPassive "Passive previously."] ++
  whenPlanApplies x.disposition.isSome (exitLossDetails e) ++
  [rule "Participation.",
   instructionIf activity.material "Meets participation test.",
   rule "Regular.",
   rule "Continuous.",
   rule "Substantial.",
   instructionIf x.work.limitedPartnershipOnly "Limited interest needs regulatory exception.",
   instructionIf x.work.specialFarming2032A "Apply §2032A retirement and survivor rule.",
   instructionIf (close || service) "Corporate participation.",
   ratioIf (close || service) x.participatingOwnersBP 10000 ++ instructionIf ((close || service) && x.participatingOwnersBP > 5000) "Shareholders with majority of stock value materially participate.",
   instructionIf (close && !service && qualified x.companyStaff true) "Staff and expenses alternative.",
   countIf personal (combined x.work),
   instructionIf special "Individual actively participating in rental realty.",
   amountIf use (headLimit claimant),
   amountIf use (allowance claimant magi false),
   amountIf use (allowance claimant magi true),
   rule "Newer housing credits avoid phaseout.",
   rule "Use deduction-equivalent ordering.",
   amountIf use p.result.special,
   amountIf (use && creditReady) cr.ordinaryAllowance,
   amountIf (use && creditReady) cr.higherPhaseAllowance,
   amountIf (use && creditReady) cr.housingAllowance,
   balanceIf use magi,
   rule "Remove included §86 benefit.",
   rule "Restore §§85(c),135,137 exclusions.",
   rule "Restore §§219,221,250 deductions.",
   rule "Restore passive and professional rental losses.",
   instructionIf x.estateWithinTwoYearsPriorActive "Short estate continuation after decedent active participation.",
   amountIf x.estateWithinTwoYearsPriorActive (headLimit claimant),
   instructionIf (claimant == .apart) "Separate return apart all year.",
   amountIf (claimant == .apart) 12500,
   amountIf (claimant == .apart) (phaseStart claimant false),
   amountIf (claimant == .apart) (phaseStart claimant true),
   instructionIf (claimant == .livedTogetherMFS) "Bar rental allowance.",
   instructionIf (claimant == .livedTogetherMFS) "Married separate.",
   instructionIf (claimant == .livedTogetherMFS) "Spouses cohabited sometime in year.",
   ratioIf personal x.lowestIncludingSpouseBP 10000 ++ instructionIf (personal && x.lowestIncludingSpouseBP < 1000) "Active participation unavailable.",
   rule "Disregard active participation for specified credits.",
   rule "§42 housing.",
   rule "§47 rehabilitation.",
   rule "Limited partner active only under regulatory exception.",
   rule "Count spouse participation.",
   rule "Additional definitions.",
   rule "Closely held C under §465(a)(1)(B).",
   rule "Modified §269A(b) personal service corporation.",
   rule "Any interest substituted for more than ten percent.",
   rule "Any interest substituted for fifty percent or more.",
   instructionIf service "Employee owners hold more than ten percent in value.",
   rule "Regular tax as defined by §26(b).",
   amountIf use (p.specialAllowedByActivity.headD 0) ++ instructionIf use "Allocate losses, relief and credits pro rata.",
   rule "Tax-equivalent deduction equals taxable income reduction producing same regular tax reduction.",
   instructionIf gift "Gifted interest.",
   amountIf gift release.increaseBasis,
   amountIf gift release.neverDeductLoss,
   rule "Exclude qualified home interest.",
   rule "Use of tangible property for payments subject to regulatory exceptions.",
   amountIf saleConfirmed release.neverUseCredit ++ instructionIf (saleConfirmed && e.electIncreaseForCredit) "Restore basis for surrendered unused credit.",
   rule "Exclude dwelling items governed by §280A(c)(5).",
   rule "Treat consolidated group as one absent regulatory exception.",
   instructionIf trust "Estate or trust distribution.",
   amountIf trust release.increaseBasis,
   amountIf trust release.neverDeductLoss,
   instructionIf x.ptp "Separate each PTP without rental relief. Pool only excess housing and rehabilitation credit." ++
     amountIf x.ptp pooledCredit,
   rule "PTP definition.",
   rule "Traded on established securities market.",
   rule "Readily tradable on secondary market or substantial equivalent.",
   instructionIf (x.ptp && !e.entirePartnershipInterest) "Require whole PTP interest to release.",
   instructionIf (x.owner == .regulatedQualifiedPTPOnly && x.ptp) "RIC included for qualified PTP items.",
   rule "Treasury regulations.",
   rule "Activity and participation.",
   rule "Recharacterize specified passive amounts.",
   rule "Recharacterize qualifying limited partner net income.",
   rule "Allocate passive credit tax and expenses.",
   rule "Account for marital and filing changes."]

def lettingWithPriorLoss : ActivityLimit :=
  { work := Passive.work 1200 3000, current := -24000, earlierLoss := 2000, wasPassive := true,
    credits := ⟨.ordinary,125000,90000,0,0,0,0,0,0,0⟩ }

def inheritedPassiveSale : ActivityLimit :=
  { lettingWithPriorLoss with disposition := some (caseExit (.death 56000)) }

theorem gifted_suspended_deduction_capitalized_only :
    transfer false (caseExit .gift) = some ⟨0,0,0,30000,30000,0⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
