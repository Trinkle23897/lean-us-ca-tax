import TaxLaw.DebtCeilingsByDate
import TaxLaw.AutoInterest
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Interest
deriving instance DecidableEq for Interest.Security

inductive InsuranceProvider163 where
  | veterans | fha | rural | privateQualified | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Finance163 where
  home : HomeLoan
  heldByTrustOrEstate : Bool
  qualifyingBeneficiaryResidence : Bool
  premium : AnnualTaxLaw.Premium
  issuer : InsuranceProvider163
  allocatedLater : Nat
  loanPaidOffEarly : Bool
  cars : List AutoLoan
  magiWithForeignAddbacks : Int
  joint : Bool
  deriving Repr, ToJson, FromJson

def residenceBalance (x : Finance163) : Option Interest.Split :=
  let s := x.premium.separate
  let y := x.premium.taxYear
  if !(y==2025 || y==2026) || (x.joint && s) || (calculateLoan s x.home).toOption.isNone then none
  else if !qualifies s x.home || (x.heldByTrustOrEstate && !x.qualifyingBeneficiaryResidence) then some {}
  else
    let tranche := trace x.home.loan (10000*y+101)
    if tranche != trace x.home.loan (10000*y+1231) then none else some tranche

def homeBenefit163 (x : Finance163) : Option (Nat × Nat) := do
  let b ← residenceBalance x
  let cap := usLimit x.premium.separate b
  let insurance ← AnnualTaxLaw.insuranceAmount false x.premium
  let eligible := cap>0 && x.issuer != .other
  return (amount x.home cap, if eligible then insurance else 0)

def carClaimByYear (x : Finance163) : Option Nat :=
  let y := x.premium.taxYear
  let keys := x.cars.map (·.key)
  let traceable := x.cars.all fun p =>
    p.origin.year==y && p.origin.date.valid && p.origin.date.year≤y && p.origin.car.ratingLbs>0 &&
    p.origin.expectedPersonalBpsAtOrigination≤10000 && p.tracingAndOriginalFactsReviewed && p.claimedElsewhere≤possible p &&
    p.refinancing.all (fun r => r.date.valid && r.date.year≤y && p.origin.date.stamp≤r.date.stamp)
  if !traceable || keys.length != keys.eraseDups.length || (x.joint && x.premium.separate) then none
  else
    let block := (x.magiWithForeignAddbacks.toNat - (if x.joint then 200000 else 100000)+999)/1000
    some (min 10000 (x.cars.map carPaid).sum - 200*block)

def automobileItems163 (x : Finance163) : List EstimateLine :=
  let c := carClaimByYear x
  let use := knownDollars c
  let eligible := baseLine c.isSome (x.cars.map carPaid).sum
  let n := fun (f : AutoLoan → Bool) => numbers c.isSome (x.cars.filter f).length
  let k := fun t => n (fun v => v.origin.typeOfFinancing==t)
  let testCar := fun (f : Car → Bool) => n (fun v => f v.origin.car)
  [use ++ missingEstimate c.isNone "Check VIN keys, refinancing, loan tracing and year.",eligible,
   n (fun v => v.origin.typeOfFinancing != .purchase),k .fleet,k .commercialOnly,k .lease,k .salvageTitle,k .scrapOrParts,
   n (·.vinOnReturn),baseLine c.isSome (min 10000 (x.cars.map carPaid).sum),use,
   signedLine c.isSome x.magiWithForeignAddbacks,testCar vehicle,testCar (·.originalUseByBorrower),
   testCar (·.primarilyPublicRoadNotOnlyRails),testCar (fun a => a.wheels≥2),
   testCar (fun a => a.kind != .other),testCar (·.cleanAirTitleII),testCar (fun a => a.ratingLbs<14000),
   testCar (·.finalAssemblyCompleteInUS),eligible,testCar (·.finalAssemblyCompleteInUS),
   baseLine c.isSome ((x.cars.filter usable).map (fun p => (p.refinancing.map newPrincipal).getD 0)).sum,
   n (fun v => v.origin.related267or707 || v.refinancing.any (·.relatedCreditor))]

def housingItems163 (p : Finance163) : List EstimateLine :=
  let home := p.home
  let loan := home.loan
  let pre := p.premium
  let b := (residenceBalance p).getD {}
  let benefits := homeBenefit163 p
  let good := benefits.isSome
  let ins := knownDollars (benefits.map Prod.snd)
  let allowed := knownDollars (benefits.map Prod.fst)
  let s := pre.separate
  let covered := b.size>0
  let value := baseLine good
  let legacy := if s then 500000 else 1000000
  let cutoff := if s then 375000 else 750000
  let equityLimit := equity s b.size home.valueForEquityLimit b.acquired
  let old := value b.grandfather
  let term := loan.refinancing
  let retainedAmount := baseLine (good && term.isSome) (min loan.principal ((term.map (·.immediatelyBefore)).getD 0))
  let last := fun k => numbers (good && term.isSome && k) ((term.map lastProtected).getD 0)
  let protection := term.any (·.originalAmortizes)
  let suspended := pre.taxYear==2025
  let selected := match home.home with | .second a r .. => (a,r) | _ => (false,true)
  let coop := match home.security with | .tenantStock216 .. => secured home.security | _ => false
  let exemptPrepay := [InsuranceProvider163.veterans,.rural].contains p.issuer
  let residence := metTest covered
  [residence,allowed ++ missingEstimate (!good) "Single stable eligible debt and allocated annual payments required.",
   value (usLimit s b),value 0,residence,value b.acquired,metTest loan.tracedAcquisition,metTest (secured home.security),
   retainedAmount,value legacy,value equityLimit,value home.valueForEquityLimit,value b.acquired,value (if s then 50000 else 100000),
   old,old,taxLine (good && b.grandfather>0) "Outside acquisition cap.",value (legacy-b.grandfather),
   old,metTest (loan.origin.valid && loan.origin.stamp≤19871013 && loan.continuouslySecuredSince19871013),
   retainedAmount,last true,last protection,last (!protection),ins,
   numbers good (AnnualTaxLaw.premiumSteps pre),taxLine (pre.contractYear<2007) "No insurance deduction.",
   metTest suspended,baseLine suspended 0,baseLine suspended 0,value cutoff,value 0,value cutoff,
   taxLine (pre.taxYear≥2026) "Termination clause inapplicable.",value b.legacy,
   metTest (loan.binding.isSome && oldDate loan.origin loan.binding),retainedAmount,last true,
   taxLine good "Apply §108(h)(2) separately."] ++ automobileItems163 p ++
  [residence,residence,metTest (covered && home.home== .principal),metTest (covered && selected.1),
   metTest s,metTest (s && 1+home.spouseHomes≤2),taxLine s "One each absent consent.",
   metTest (selected.1 && !selected.2),metTest coop,metTest (home.security== .protectionInForce19860816IsOnlyDefect),
   metTest (p.heldByTrustOrEstate && p.qualifyingBeneficiaryResidence),metTest (p.issuer != .other),
   metTest ([InsuranceProvider163.veterans,.rural,.fha].contains p.issuer),metTest (p.issuer== .privateQualified),
   baseLine (!exemptPrepay) p.allocatedLater ++ taxLine (!exemptPrepay && p.loanPaidOffEarly) "Undeducted balance lost."]

def carWithHome (n : Int) : Finance163 :=
  ⟨ftbLoan true,false,false,AnnualTaxLaw.annualInsurance 2025,.privateQualified,0,false,
    (loanSample 100000 true).loans,n,false⟩

theorem personal_car_phase_step :
    carClaimByYear (carWithHome 100000)=some 4200 ∧ carClaimByYear (carWithHome 100001)=some 4000 := by decide

end TaxLaw.IncomeDeductionsLaw
