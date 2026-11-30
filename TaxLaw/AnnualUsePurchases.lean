import TaxLaw.RetailAndJetReporting
import TaxLaw.AmnestyApplications
import TaxLaw.PersonalPaymentRoute

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive AnnualForm where
  | individual18501 | corporate18601 | partnership18633 | partnership18633_5 | exempt23771 | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AnnualUseClass where
  | ordinary | hcdAnnualMobilehomeOrCommercialCoach | ohvIdentificationOrPermanentTrailer
  | vehicleVesselAircraft | lease | tobacco (registeredConsumer : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson
structure ReturnPurchase where
  bought : Date
  liability : Date
  kind : AnnualUseClass
  tradeOrBusiness : Bool
  individualSalesPrice : Nat
  part1AndConstitutionTax : Nat
  bradleyBurnsTax : Nat
  districtTax : Nat
  dischargedWithPermittedRetailer : Nat
  deriving Repr, ToJson, FromJson
def useBalance (p : ReturnPurchase) :=
  p.part1AndConstitutionTax + p.bradleyBurnsTax + p.districtTax - p.dischargedWithPermittedRetailer
def permittedPurchase (p : ReturnPurchase) := p.kind == .ordinary || p.kind == .tobacco false
def qualifiedPurchase (p : ReturnPurchase) :=
  p.bought.valid && p.liability.valid && p.bought.stamp ≤ p.liability.stamp &&
    permittedPurchase p && useBalance p > 0
def smallPurchase (p : ReturnPurchase) :=
  Returns.smallItem ⟨true,false,.tangible,true,p.tradeOrBusiness,p.individualSalesPrice,false,false⟩
structure UsePeriod where
  starts : Date
  ends : Date
  requiredForm : AnnualForm
  sellerPermitOrRegistrationRequiredPart1 : Bool
  marriedFilingSeparately : Bool
  deriving Repr, ToJson, FromJson
def yearCovers (p : UsePeriod) (x : ReturnPurchase) :=
  withinProgram p.starts p.ends x.bought && withinProgram p.starts p.ends x.liability
def eligibleYear (p : UsePeriod) :=
  p.requiredForm != .other && !p.sellerPermitOrRegistrationRequiredPart1 &&
    p.starts.valid && p.ends.valid && p.starts.year ≥ 2010 && p.starts.stamp ≤ p.ends.stamp
def spouseElection (p : UsePeriod) := p.requiredForm == .individual18501 && p.marriedFilingSeparately
structure UseOnIncome where
  year : UsePeriod
  original : Bool
  filed : Date
  dueIncludingApplicableExtensions : Date
  allPurchases : List ReturnPurchase
  reportedAsQualified : Option Nat
  reportsHalf : Bool
  tableAmountBeforeShare : Option Nat
  followedTableInstructions : Bool
  agiDollars : Int
  otherYearOrFormPublishedTableCents : Option Nat
  paymentsAndCredits : Nat
  incomeTaxWithPenaltiesAndInterest : Nat
  deriving Repr, ToJson, FromJson
def timelyUseReturn (x : UseOnIncome) :=
  x.filed.valid && x.dueIncludingApplicableExtensions.valid && x.filed.stamp ≤ x.dueIncludingApplicableExtensions.stamp
def acceptableUse (x : UseOnIncome) :=
  x.original && x.year.requiredForm != .other && x.filed.valid &&
    (x.filed.year ≥ 2018 || timelyUseReturn x)
def coveredPurchases (x : UseOnIncome) :=
  x.allPurchases.filter fun p => yearCovers x.year p && qualifiedPurchase p
def useCanElect (x : UseOnIncome) :=
  eligibleYear x.year && acceptableUse x && !(coveredPurchases x).isEmpty
def hasUseElection (x : UseOnIncome) :=
  useCanElect x && x.reportedAsQualified.isSome
def useLedgerOK (x : UseOnIncome) :=
  x.year.ends.valid && x.year.ends.stamp ≤ x.filed.stamp &&
    x.allPurchases.all (fun p => yearCovers x.year p && p.bought.stamp ≤ p.liability.stamp) &&
    (!x.reportsHalf || spouseElection x.year)
def yearlyTable (x : UseOnIncome) : Option Nat :=
  if x.year.starts.year == 2025 && x.year.requiredForm == .individual18501 then
    some (Returns.lookup x.agiDollars * 100)
  else x.otherYearOrFormPublishedTableCents
def annualSmall (x : UseOnIncome) := (((coveredPurchases x).filter smallPurchase).map useBalance).sum
def annualOther (x : UseOnIncome) := (((coveredPurchases x).filter fun p => !smallPurchase p).map useBalance).sum
def estimatesSmall (x : UseOnIncome) :=
  x.year.starts.year ≥ 2011 && annualSmall x > 0 && x.tableAmountBeforeShare.isSome
def protectedSmallUse (x : UseOnIncome) :=
  hasUseElection x && estimatesSmall x && x.followedTableInstructions && x.tableAmountBeforeShare == yearlyTable x
def computedQualified (x : UseOnIncome) : Option Rat := do
  let small ← if estimatesSmall x then yearlyTable x else some (annualSmall x)
  let actual := small + annualOther x
  return if x.reportsHalf && spouseElection x.year then (actual : Rat)/2 else actual
def usePaidFirst (x : UseOnIncome) :=
  let reported := x.reportedAsQualified.getD 0
  if x.year.starts.year ≥ 2015 then
    (Returns.applyFirst x.paymentsAndCredits reported x.incomeTaxWithPenaltiesAndInterest).toUse
  else min reported (x.paymentsAndCredits - x.incomeTaxWithPenaltiesAndInterest)
def annualUseRows (src : String) (x : UseOnIncome) : Plan RegionalEffect :=
  let p := x.year
  let applies := useCanElect x
  let election := hasUseElection x
  let separate := spouseElection p
  let has := fun k => x.allPurchases.any (fun t => t.kind == k)
  let small := annualSmall x
  let other := annualOther x
  let table := estimatesSmall x
  let computed := computedQualified x
  let ready := useLedgerOK x && computed.isSome
  let reported := x.reportedAsQualified.getD 0
  let correct := ready && computed == some (reported : Rat) &&
    (x.tableAmountBeforeShare.isNone || protectedSmallUse x)
  let paid := usePaidFirst x
  let exempt := fun b => regionalRow b "Excluded from the qualified-use-tax election."
  ⟨src,[regionalRow applies "May elect to report and remit on income return.",
    regionalRow election "Reporting constitutes election.",
    regionalRow (applies && separate) "Either all or half may be reported.",
    regionalRow (election && separate && x.reportsHalf) "Other half remains unbound.",
    regionalRow election "Irrevocable. Return also counts under Sales and Use Tax Law.",
    regionalRow true "Apply return and purchase definitions.",retailCriterion (acceptableUse x),
    retailCriterion (!(coveredPurchases x).isEmpty),retailCriterion (small > 0),
    regionalAmount (small > 0) small,
    regionalRow (p.starts.year ≥ 2011) "Make annual AGI table available to FTB for instructions." ++
      dueOn (p.starts.year ≥ 2011) ⟨p.starts.year,7,30⟩ ++
      regionalAmount (table && (yearlyTable x).isSome) ((yearlyTable x).getD 0),
    regionalRow (other > 0) "Use actual outstanding tax including local and district liability." ++
      regionalAmount (other > 0) other,
    exempt (x.allPurchases.any fun t => !permittedPurchase t),
    exempt (has .hcdAnnualMobilehomeOrCommercialCoach || has .ohvIdentificationOrPermanentTrailer),
    exempt (has .vehicleVesselAircraft),exempt (has .lease),exempt (has (.tobacco true)),
    regionalRow election "Include all qualified purchases. Required amount before any form rounding." ++
      measured (election && ready) (computed.getD 0) ++
      seek (election && !correct) "Reconcile actual totals, table, return rounding, period and share.",
    regionalRow election "Report and remit for year liability incurred." ++
      seek (!useLedgerOK x) "Check year of purchase and liability, filing and split.",
    regionalRow election "State, Bradley-Burns and district penalties and interest apply.",
    regionalRow election "Refund and credit claims follow Chapter 7 beginning at §6901.",
    regionalRow (election && correct && paid == reported) "Timely qualified-use-tax report and remittance.",
    regionalRow election "Other understatements remain assessable subject to applicable limits." ++
      regionalRow (protectedSmallUse x) "Board barred from determining additional tax on these small nonbusiness purchases.",
    regionalRow (election && p.starts.year ≥ 2015) "Apply payments and annual credits to reported use tax first." ++
      regionalAmount election paid,
    retailCriterion (p.starts.year ≥ 2015),
    regionalRow p.sellerPermitOrRegistrationRequiredPart1 "Permit or registration requirement excludes election.",
    retailCriterion (p.starts.year ≥ 2010),retailCriterion (p.starts.year ≥ 2011)]⟩

structure UnelectedUse where
  person : UsePeriod
  purchase : ReturnPurchase
  selectedIncomeReturn : Bool
  directPermit7051_3 : Bool
  otherwiseRegisteredOrMustRegister : Bool
  deriving Repr, ToJson, FromJson
def annualBuyerRows (src : String) (x : UnelectedUse) : Plan RegionalEffect :=
  let p := x.person
  let t := x.purchase
  let available := p.starts.year ≥ 2012 && withinProgram p.starts p.ends t.liability && qualifiedPurchase t
  let declined := eligibleYear p && yearCovers p t && !x.selectedIncomeReturn
  let noFiling := p.requiredForm == .other
  let registered := x.otherwiseRegisteredOrMustRegister || p.sellerPermitOrRegistrationRequiredPart1
  let alternate := noFiling && (!x.directPermit7051_3 || !registered)
  let mixed := noFiling && x.directPermit7051_3 != registered
  let yes := available && (declined || alternate) && !mixed
  ⟨src,[regionalRow yes "Pay qualified use tax directly to the board." ++ dueOn yes ⟨t.liability.year+1,4,15⟩,
    retailCriterion yes,retailCriterion declined,
    retailCriterion alternate ++ seek (available && mixed) "Literal disjunctive test passes. Resolve direct permit or registration and governing return schedule.",
    regionalAmount available (useBalance t),
    regionalRow true "Original return of a type specified in §6452.1(d)(1)."]⟩

def springPersonalPurchase (price tax : Nat) : ReturnPurchase :=
  ⟨⟨2025,3,1⟩,⟨2025,3,2⟩,.ordinary,false,price,tax,0,0,0⟩
def halfUseReturn : UseOnIncome :=
  let period : UsePeriod := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,.individual18501,false,true⟩
  ⟨period,true,⟨2026,4,12⟩,⟨2026,4,15⟩,[springPersonalPurchase 99999 7200,springPersonalPurchase 100000 7200],
   some 7200,true,none,false,100000,none,7000,20000⟩
def incomeUseLookup (n : Nat) :=
  { halfUseReturn with reportedAsQualified := some ((7200+n)/2), tableAmountBeforeShare := some n,
                       followedTableInstructions := true }
theorem use_reporting_threshold :
    computedQualified halfUseReturn = some 7200 ∧
    annualSmall halfUseReturn = 7200 ∧ usePaidFirst halfUseReturn = 7000 ∧
    computedQualified (incomeUseLookup 1100) = some 4150 ∧
    protectedSmallUse (incomeUseLookup 1100) = true ∧
    protectedSmallUse (incomeUseLookup 1000) = false ∧
    smallPurchase {(springPersonalPurchase 10 1) with tradeOrBusiness := true} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
