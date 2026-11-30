import TaxLaw.FarmAndRoadRefunds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def otherFuelProvision : FuelUseClass → String
  | .taxed4041ChangedUseOrResold _ => "a"
  | .busOther4041or4081 _ => "b"
  | .farm4041 _ => "c"
  | .museumOrSpecial4041l _ => "d"
  | .blendstockNeverUsedForFuel false => "h1"
  | .blendstockNeverUsedForFuel true => "h2"
  | .exemptDieselOrKerosene _ => "l1"
  | .dieselTrain _ => "l3"
  | .aircraftKerosene .commercial => "l4A"
  | .aircraftKerosene .businessNoncommercial4081 | .aircraftKerosene .noncommercial4041 => "l4B"
  | .aircraftKerosene .exemptForeignTradeOrOther => "l4C"
  | .governmentDieselOrKerosene => "l5A"
  | .blockedPumpKerosene => "l5Bi"
  | .extremeColdHeatingMix => "l5Bii"
  | .qualifiedWaterEmulsion _ => "m"
  | _ => ""

def otherSubclaim (y : FuelUseYear) (branch : String) :=
  (fuelLines y).filter (fun q => otherFuelProvision q.fuelUse == branch)

-- §6427(a)–(h).
def purchasersOfFuel (y : FuelUseYear) : CreditRows :=
  let ok := (fuelYearAmounts y).isSome
  let active := fun (branch : String) => !(otherSubclaim y branch).isEmpty
  let amount := fun (branch : String) => allowedFuel ok (otherSubclaim y branch)
  let buses := (otherSubclaim y "b").filterMap busAssignment
  let assigned := (otherSubclaim y "b").any (fun x => payeeOnFuel x == .registeredVendor)
  let special := active "d"
  [[amount "a", note true "Purchaser changing use or reselling §4041(a)(2),(3) or (c) fuel"],
   [note (active "a") "Start with tax on sale"],
   [note (active "a") "Subtract hypothetical tax imposed on actual use"],
   [note (active "b") "Nongasoline fuel taxed under §4041(a) or §4081 used in a passenger bus"],
   [note (buses.any (·.paidOpenToPublic)) "Public transportation for compensation"],
   [note (buses.any (·.schoolStudentsOrEmployees)) "Students or employees of schools within §4221(d)(7)(C)"],
   [amount "b"],
   [fractional (buses.any reducedBus) 74 1000, note true "Subtract 7.4 cents per gallon from aggregate tax rate"],
   [note (buses.any (·.schoolStudentsOrEmployees)) "School transportation excepted from reduction"],
   [note (buses.any localBus) "Qualified paid intracity bus excepted"],
   [note (buses.any (·.paidOpenToPublic)) "Open to the public"],
   [note (buses.any (fun b => b.scheduled && b.regularRoutes)) "Both scheduled and along regular routes"],
   [note (buses.any localBus) "Local bus qualification required"],
   [note (active "b") "Local buses must meet capacity and government support tests"],
   [countWhen (buses.any (·.adultSeatsExcludingDriver ≥ 20)) 20],
   [note (buses.any (·.stateLocalContractOrSubsidyAboveNominal)) "State or local government contract or more than nominal subsidy"],
   [money (buses.any (fun b => !eligibleBus b)) 0],
   [note assigned "Assign reduced-rate recovery to ultimate vendor on purchaser's proper waiver"],
   [note assigned "Vendor must be §4101 registered"],
   [note assigned "Vendor must meet §6416(a)(1)(A), (B) or (D)"],
   [amount "c", note true "Apply §6420 farm uses and deemed purchaser rules to the specified §4041 fuels"],
   [note special "Aviation use under a special exemption"],
   [note special "Qualifying §4081 gasoline"],
   [note special "Qualifying §4041 fuel"],
   [amount "d", note special "Museum's own aircraft or vehicle used exclusively for §4041(h)(2)(C), or qualifying §4041(l) flight"]] ++
  (["Subject to §6427(k)", "Historical §6426 business mixtures included sustainable aviation mixtures",
    "Historical alternative fuel sold or used for §6426(d)(1) purposes in business",
    "No duplication of amounts allowed under §6426","Required §4101 registration for alternative fuel and mixtures",
    "Foreign production and use exclusion under §6426(i)","Apply separate payment sunset dates",
    "Alcohol ended in 2011","Biodiesel ended in 2024","Alternative fuel ended in 2024",
    "Alternative fuel mixture payments ended in 2011","Sustainable aviation mixture payments ended in 2024",
    "Subsection (f) repealed","Subsection (g) repealed"].map (fun s => [note true s])) ++
  [[amount "h1",note (active "h1") "Establish blend stock or additive never used to make gasoline"],
   [amount "h2",note (active "h2") "Establish blend stock never used to make diesel"]]

def regularClaim (b : FuelBatch) :=
  match b.window with | .regularQuarter _ => true | _ => false

-- §6427(i)–(k).
def fuelClaimTerms (y : FuelUseYear) : CreditRows :=
  let ok := (fuelYearAmounts y).isSome
  let regular := y.submitted.filter regularClaim
  let specials := y.submitted.filter (fun b => !regularClaim b)
  let paid := fun (lots : List FuelBatch) =>
    aggregateFuel ((lots.filter batchPayable).flatMap FuelBatch.facts)
  let days := fun (lots : List FuelBatch) => lots.map (fun b => clause ok False (CreditEffect.date (paymentDeadline b.window)))
  let gov := y.person == .government
  let exempt := y.person == .exemptWithoutIncomeReturn
  [[requireReview (!ok) "Verify disjoint claim periods and one timely annual claim under the refund limitation period"],
   [money (!regular.isEmpty) 750, note true "Aggregate §§6427(a),(b),(d),(h),(l),(m),(o) and 6421"],
   [note (!regular.isEmpty) "Use in the quarter just closed"],
   [note (!regular.isEmpty) "Include earlier quarters of the tax year only where no other claim was filed"],
   [fractional ok (paid regular) 1000],
   [note true "File during the first quarter after the last included quarter"] ++ days regular,
   [note true "Exclude solely §6421(e)(2)(C) mobile equipment fuel"],
   [note true "Special filing period for earlier §6427(e)(1),(2) claims"],
   [money true 200],
   [countWhen true 7],
   [note true "Electronic filing removes the dollar threshold for those claims"],
   [note true "If unpaid beyond 45 days or 20 electronically, apply §6621 interest from filing"],
   [note true "Due by close of the first quarter after the earliest included quarter"],
   [fractional ok (paid specials) 1000, note true "Separate §6427(l)(4)(C),(5) vendor period"],
   [money true 200,money true 100,note true "Lower threshold applies to kerosene"],
   [countWhen (!specials.isEmpty) 7],
   [note (ok && y.submitted.any interestFromFiling) "§6621 interest runs from filing for qualifying delayed (b)(4), (l)(4)(C)(ii) and (l)(5) claims"],
   [note true "Vendor deadline follows the earliest included quarter"] ++ days specials,
   [note true "Applicable §4041 or §4081 procedures and penalties"],
   [note true "Examination and summons authority under §7602(a)(1)–(3)"],
   [note (gov || exempt) "Direct annual claimant"],
   [note gov "US, state, subdivision or eligible agency or instrumentality"],
   [note exempt "Exempt §501(a) organization without a subtitle A return"],
   [fractional ok (claimsBySection y 6427 true) 1000, note true "Payment under §6427(i)(2)–(4) excepted from claimant class restrictions"],
   [fractional ok (claimsBySection y 6427 false-claimsBySection y 6427 true) 1000, note true "Remainder for §34"]]

-- §6427(l)–(p).
def dieselRefundRules (y : FuelUseYear) : CreditRows :=
  let ok := (fuelYearAmounts y).isSome
  let atCode := otherSubclaim y
  let active := fun p => !(atCode p).isEmpty
  let amount := fun (p : String) => allowedFuel ok (atCode p)
  let train := active "l3"
  let air := active "l4A"
  let otherAir := active "l4B"
  let waived := (atCode "l4A" ++ atCode "l4C").any (·.waiverAssignsVendor)
  let gov := active "l5A"
  let pump := active "l5Bi"
  let cold := active "l5Bii"
  let special := gov || pump || cold
  let vendor := fun b => [note b "Ultimate vendor must be §4101 registered"]
  let proof := fun b => [note b "Vendor must meet §6416(a)(1)(A), (B) or (D)"]
  [[amount "l1",note true "Diesel or kerosene in nontaxable use, net of vendor payments"],
   [note true "§4041(a)(1) exemption for a reason other than prior taxation"],
   [amount "l3",note train "Includes diesel-powered train use"],
   [note train "Retain tank financing tax"],
   [note train "Retain §4041(a)(1)(C)(ii) train rate"],
   [note gov "Train limitation exception for exclusive use by state or subdivision"],
   [amount "l4A",note air "Commercial aviation excluding qualifying §4221(d)(3) supplies"],
   [note air "Tank financing excluded"],
   [fractional air 43 1000],
   [amount "l4B", note otherAir "Noncommercial aviation absent an independent §4041(c) exemption"],
   [note otherAir "No recovery of §4041(c) or (d)(2) tax"],
   [note otherAir "Limit §4081 recovery"],
   [note otherAir "Retain tank fee"],
   [fractional otherAir 218 1000],
   [note waived "Proper waiver assigns other eligible aviation claim to vendor"],vendor waived,proof waived,
   [note otherAir "Only the qualifying ultimate vendor claims taxable noncommercial aviation kerosene"],vendor otherAir,proof otherAir,
   [amount "l5A",note gov "Ordinary ultimate purchaser route excluded for state or local government fuel"],
   [note (pump || cold) "Nonaviation kerosene vendor provision"],
   [amount "l5Bi",note pump "Pump unsuitable for fueling highway diesel vehicles and trains"],
   [amount "l5Bii",note cold "Authorized heating-oil blend during extreme or unseasonable cold"],
   [note special "Ultimate vendor receives payment, subject to credit-card rule"],vendor special,proof special,
   [note (gov && (atCode "l5A").any (·.governmentCard)) "Qualified issuer under §6416(a)(4)(B) claims. Otherwise issuer collects tax and only purchaser claims"],
   [amount "m",note true "Business use or sale of qualifying emulsion from regular-rate diesel"],
   [note (active "m") "Recover the difference in the two rates"],
   [note (active "m") "Regular aggregate §4081 tax disregards (a)(2)(D)"],
   [note (active "m") "Incentive tax accounts for (a)(2)(D)"],
   [note true "Payments subject to Treasury regulations"],
   [note true "Treat §4041(d) tax as §4041(a) for subsections (a)–(c)"],
   [note true "Apply §6675 civil penalty"],[note true "Apply chapter 75"],[note true "Apply tribal treatment in §7871"]]

inductive FuelRecoveryIssue where
  | farmGasoline (x : FuelUseYear)
  | otherGasoline (x : FuelUseYear)
  | specialFuelUses (x : FuelUseYear)
  deriving Repr, ToJson, FromJson

def recoveryPlan : FuelRecoveryIssue → Plan CreditEffect
  | .farmGasoline y => ⟨"US:6420",farmGasRules y⟩
  | .otherGasoline y => ⟨"US:6421",priceOfGas y⟩
  | .specialFuelUses y => ⟨"US:6427",purchasersOfFuel y ++ fuelClaimTerms y ++ dieselRefundRules y⟩

abbrev refundOfDutyRule := readPlan recoveryPlan
theorem refundOfDuty_cases (k : String) (x : FuelRecoveryIssue) (v : Judgments CreditEffect) :
    resolve (refundOfDutyRule k) x = some v ↔ permits (refundOfDutyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
