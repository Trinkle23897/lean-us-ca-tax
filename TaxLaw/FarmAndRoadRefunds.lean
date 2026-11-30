import TaxLaw.FuelRecoveryPeriods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def fuelSubclaims (x : FuelUseYear) (code : Nat) :=
  (fuelLines x).filter (fun f => recoveryProvision f.fuelUse == code)
def allowedFuel (known : Bool) (s : List FuelReimbursement) :=
  fractional (known && !s.isEmpty) (aggregateFuel s) 1000
def farmAssignment (x : FuelReimbursement) :=
  match x.fuelUse with | .gasFarm f | .farm4041 f => some f | _ => none
def busAssignment (x : FuelReimbursement) :=
  match x.fuelUse with | .gasBus b | .busOther4041or4081 b => some b | _ => none

def farmGasRules (y : FuelUseYear) : CreditRows :=
  let known := (fuelYearAmounts y).isSome
  let lots := fuelSubclaims y 6420
  let forFarm := fun (test : CropUse → Bool) =>
    allowedFuel known (lots.filter (fun x => (farmAssignment x).any test))
  let trees := fun (t : CropUse) =>
    match t.task with | .incidentalTrees _ => true | _ => false
  let farms := lots.filterMap farmAssignment
  let gov := y.person == .government
  let exempt := y.person == .exemptWithoutIncomeReturn
  let payable := gov || exempt
  [[allowedFuel known lots, note known "Annual farming gasoline recovery without interest"],
   [countWhen known ((lots.filter (fun x => (farmAssignment x).any agriculturalFuel)).map FuelReimbursement.quantity).sum],
   [note known "Multiply by the §4081 rate on purchase date. Exclude §6430 tank fees where required"],
   [requireReview (!known) "Check one annual claim and income tax refund limitation period"],
   [note true "Use these farming definitions"],
   [forFarm agriculturalFuel, note true "Trade or business, on a US farm, for a qualifying farming purpose"],
   [note (farms.any farmPlace) "Includes livestock and crop farms, plantations, ranches, nurseries, ranges, qualifying greenhouses and orchards"],
   [note true "Apply the following qualifying farming purposes"],
   [forFarm (·.task == .producingOrHarvesting)],
   [forFarm (fun c => match c.task with | .handlingRawCommodity _ => true | _ => false),
    note true "Unmanufactured commodity handled by its majority producer"],
   [forFarm trees],
   [note (farms.any trees) "Planting, cultivating, caring for or cutting trees"],
   [forFarm (·.task == .incidentalTrees false), note (farms.any trees) "Preparation for market excludes milling"],
   [note (farms.any trees) "Tree activity must be incidental to farming"],
   [forFarm (·.task == .managementOrMaintenance)],
   [note (farms.any (·.user != .operator)) "Apply the deemed user rule for outsourced production or harvesting"],
   [forFarm (·.user == .thirdParty), note true "Owner, tenant or operator treated as user and purchaser"],
   [forFarm (fun f => match f.user with | .applicatorBuyingFuel _ => true | _ => false),
    note true "Exception for a fertilizer or other applicator who bought the fuel"],
   [forFarm (·.directFlightToUSFarms)],
   [note true "Apply §4083(a) gasoline definition"],
   [fractional known (lots.map (·.refundedOtherwiseMills)).sum 1000,
    note true "Exclude exempt fuel and subtract other payments or refunds to any person for the same fuel"],
   [note true "Apply compatible §4081 procedures and penalties"],
   [note true "Examination and summons powers under §7602(a)(1)–(3)"],
   [note true "Do not apply the fractional-dollar discretion of §7504"],
   [note true "Subject to Treasury payment regulations"],
   [allowedFuel (known && payable) lots],
   [note gov "Direct payment to the US, a state, a subdivision or eligible agency or instrumentality"],
   [note exempt "§501(a) organization without a subtitle A filing requirement"],
   [allowedFuel (known && !payable) lots, note (!payable) "Use §34 income tax credit"],
   [note true "Former subsection (h) repealed"],
   [note true "§4041(f) governs special fuel farm exemptions"],
   [note true "Civil penalty under §6675"],
   [note true "Criminal and forfeiture rules of chapter 75"],
   [note true "Apply §7871 to eligible tribal governments and subdivisions"]]

def nonroad (x : FuelReimbursement) :=
  match x.fuelUse with | .gasOffroad w => some w | _ => none
def specialMobile (x : FuelReimbursement) :=
  match x.fuelUse with | .gasOffroad (.machinery m) => some m | _ => none
def priceOfGas (y : FuelUseYear) : CreditRows :=
  let ok := (fuelYearAmounts y).isSome
  let lots := fuelSubclaims y 6421
  let buses := lots.filterMap busAssignment
  let off := lots.filterMap nonroad
  let tools := lots.filterMap specialMobile
  let train := lots.filter fun g => match g.fuelUse with | .trainGas _ => true | _ => false
  let air := lots.filter fun g => match g.fuelUse with | .aviationGas _ => true | _ => false
  let boat := fun x => match x with | OffRoadWork.motorboat _ => true | _ => false
  let amt := fun (test : FuelReimbursement → Bool) => allowedFuel ok (lots.filter test)
  let gov := y.person == .government
  let exempt := y.person == .exemptWithoutIncomeReturn
  [[amt (fun f => (nonroad f).isSome), note true "Ultimate purchaser, off-highway use and applicable §4081 rate"],
   [note (!buses.isEmpty) "Automobile bus use"],
   [note (buses.any (·.paidOpenToPublic)) "Compensated public passenger land transportation"],
   [note (buses.any (·.schoolStudentsOrEmployees)) "Transportation of school students and employees"],
   [amt (fun f => (busAssignment f).any eligibleBus)],
   [money (buses.any fun b => !eligibleBus b) 0, note true "Unscheduled and irregular public routes require 20 adult seats plus driver"],
   [amt (fun f => is4221Sale f.fuelUse), note true "§4221(a)(2)–(6) sale overrides airplane and train limits and precludes off-highway claim"],
   [requireReview (!ok) "Check one annual claim per subsection and income tax refund deadline"],
   [note true "Aggregate eligible quarterly use with §6427(i)(2)"],
   [note (lots.any fun f => is4221Sale f.fuelUse) "Sale date is deemed use date"],
   [note true "Apply statutory gasoline and highway definitions"],
   [note true "§4083(a) gasoline"],
   [amt (fun f => (nonroad f).any offRoadAllowed), note true "Business or §212 activity subject to highway exclusions"],
   [money (off.any fun x => match x with | .ordinary _ b _ => b | _ => false) 0],
   [money (off.any fun x => match x with | .ordinary _ _ b => b | _ => false) 0],
   [note (off.any boat) "Motorboat use generally excluded"],
   [amt (fun f => (nonroad f).any boat), note true "Exception for vessels employed in fisheries or whaling"],
   [amt (fun f => (specialMobile f).any mobileExempt)],
   [note (!tools.isEmpty) "Apply both special machinery tests"],
   [note (tools.any purposeBuilt) "Chassis design qualifies"],
   [note (tools.any (·.countedHighwayMiles < 7500)) "Annual mileage qualifies"],
   [note (!tools.isEmpty) "Use all three design requirements"],
   [note (tools.any (·.permanentNontransportMachine)) "Permanent nontransport machine for an eligible operation"],
   [note (tools.any (·.solelyCarriageAndMount)) "Specially designed carriage or mount for this equipment only"],
   [note (tools.any (·.otherLoadsNeedStructuralChange)) "Other load transport would require substantial structural change"],
   [note (!tools.isEmpty) "Fewer than 7,500 public highway miles. Omit use by a qualifying §501(a) and (c) exempt entity"],
   [note true "§6420(c)(1)–(3) farm use is outside §6421"],
   [note (!air.isEmpty) "Apply aviation exceptions absent a §6421(c) sale"],
   [money (air.any fun f => match f.fuelUse with | .aviationGas false => true | _ => false) 0],
   [allowedFuel ok air, note true "For post-September 1995 purchases leave LUST and up to 4.3 cents per gallon"],
   [allowedFuel ok train],
   [note (!train.isEmpty) "Retain the tank fee"],
   [note (!train.isEmpty) "Retain the §4041(a)(1)(C)(ii) rate portion"],
   [note true "Apply compatible §4081 procedures and penalties"],
   [note true "Examination and summons powers under §7602(a)(1)–(3)"],
   [note true "Treasury may prescribe payment conditions"],
   [note (gov || exempt) "Eligible direct annual claimant under (a) or (b)"],
   [note gov "United States, state or subdivision, or eligible agency or instrumentality"],
   [note exempt "§501(a) exempt organization without a subtitle A filing requirement"],
   [fractional ok (claimsBySection y 6421 true) 1000, note true "Quarterly claims excepted from public or exempt claimant limitation"],
   [fractional ok (claimsBySection y 6421 false-claimsBySection y 6421 true) 1000],
   [note true "Civil penalty under §6675"],[note true "Chapter 75 penalties"],[note true "Tribal treatment under §7871"]]

end TaxLaw.BusinessCreditsLaw
