import TaxLaw.FuelPurchaseExemptions
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive CommonFuelRelief where
  | dyed | bulk | rail | exportRoute (method : Nat) | consular (treaty reciprocal : Bool)
  | military | federal | train
  | blendIndustry | blendAtFacility | blendNoSale | blendSale | blendResale
  deriving DecidableEq, Repr
def availableFuelRelief (e : FuelTransaction) (reason : SpecificFuelGround) : List CommonFuelRelief :=
  if !qualifyingGround e reason then [] else
  match reason with
  | .dyed .. => [.dyed] | .bulk .. => [.bulk] | .rail .. => [.rail]
  | .exportContract _ _ _ mode => [.exportRoute (exportRoute mode)]
  | .consular _ _ _ _ treaty reciprocal => [.consular treaty reciprocal]
  | .armedForces .. => [.military] | .federalSupplier .. => [.federal] | .train .. => [.train]
  | .blendIndustrial .. => [.blendIndustry]
  | .blendEntryOrRemoval _ approved sale finishes doubt card =>
    (if approved then [.blendAtFacility] else []) ++
    (if !sale && !finishes then [.blendNoSale] else []) ++
    (if sale && unexpiredBuyerCard true doubt (fuelDay e) card then [.blendSale] else [])
  | .blendResale .. => [.blendResale]
def fuelExemptionRows (src : String) (x : ExciseFuelEvent) : Plan FuelEffect :=
  let diesel := src == "60100"
  let e := x.transaction
  let applicable := diesel == (fuelProduct e == .diesel)
  let active := if applicable then x.grounds.flatMap (availableFuelRelief e) else []
  let applies := fun (g : CommonFuelRelief) => fuelTerm (active.contains g)
  let taxable := taxableFuelAfterExemptions x
  let use := tankCategory e
  let tank := fun (u : FuelSale.EndUse) => fuelTerm (applicable && use == u)
  let start := [fuelVolumeRow applicable "Taxable volume after the listed exemptions." taxable ++
    fuelTaxRow (applicable && taxable > 0) taxable (standardFuelRate (fuelProduct e) (fuelDay e))]
  let dyed := [applies .dyed "Qualifying dyed diesel removal, entry or sale.",
    applies .dyed "The otherwise liable person is a registrant.",
    applies .dyed "Terminal removal, if any, is from an approved terminal.",
    applies .dyed "The product meets section 60101 dye and marking requirements."]
  let shipment := [
    applies .bulk "Bulk transfer to refinery or terminal. All persons, including the terminal operator, are qualified.",
    applies .rail "Rail removal qualifies.",
    applies .rail "Movement by railcar from an approved refinery to an approved terminal.",
    applies .rail "Same qualified operator at both sites.",
    applies .rail "No vessel or pipeline service except crude oil supply.",
    fuelTerm ([1,2,3].any fun n => active.contains (.exportRoute n))
       "Contract requires and supplier makes shipment outside California.",
    applies (.exportRoute 1) "Supplier-operated facilities.",
    applies (.exportRoute 2) "Delivery to carrier, customs broker or forwarding agent irrespective of who hired them.",
    applies (.exportRoute 3) "Actual export on vessel clearing a California port for a port outside California."]
  let endUse := [
    fuelTerm (applicable && FuelSale.exemptDelivery use) "The qualifying tank delivery is exempt from backup tax." ++
      fuelTerm (applicable && independentRefundedSale e && taxable > 0)
        "Evaluate the separate sale of previously refunded fuel.",
    tank .farm "Use on a farm for farming.",tank .bus "Exempt bus operation.",
    tank .offRoad "Diesel highway vehicle operated off road.",
    tank .governmentOwnedOperated "Vehicle owned and operated by a qualifying government entity.",
    tank .us "Use by the United States or its agencies or instrumentalities."]
  let treaty := active.any (fun g => match g with | .consular exactTreaty _ => exactTreaty | _ => false)
  let reciprocal := active.any (fun g => match g with | .consular _ granted => granted | _ => false)
  let consulate := [fuelTerm (treaty || reciprocal) "Qualifying certified-card consular fuel and vehicle with no local private occupation for gain.",
    fuelTerm treaty "Applicable national, state and municipal tax exemption treaty.",
    fuelTerm reciprocal "Foreign government grants similar relief to US representatives."]
  let blend := [
    applies .military "Sale to US armed forces for ships, aircraft or use outside California.",
    applies .blendIndustry "Pipeline or vessel blendstock received by a licensed industrial user.",
    applies .blendAtFacility "Licensed supplier and receipt at approved facility.",
    applies .blendNoSale "Licensed supplier without sale or use in finished gasoline.",
    applies .blendSale "Licensed supplier with sale and credible unexpired blendstock certificate.",
    applies .blendResale "Resale following exemption under paragraph 8 or 9 with valid credible certificate."]
  let train := applies .train "Supplier sale for train or other off-highway use with required retained certificate."
  let trade := [fuelTerm applicable "Apply these shipping intermediary definitions.",
    fuelTerm applicable "A carrier transports others' property for compensation, including common and contract carriers.",
    fuelTerm applicable "A forwarding agent prepares property for shipment or arranges shipment as a business."]
  ⟨src,if diesel then start ++ dyed ++ shipment ++ endUse ++ consulate ++
     [train,applies .federal "Supplier sale to the United States or its agencies or instrumentalities."] ++ trade
    else start ++ shipment ++ consulate ++ blend ++ [train] ++ trade⟩
def exciseExemptionExample (diesel : Bool) : ExciseFuelEvent :=
  if diesel then ⟨.backup (deliveryExample true) (.farm true true),[]⟩
  else ⟨.ordinary {taxedMoveExample false with movement := .refinery true false true true true},
     [.rail true true true false false]⟩
theorem separate_sale_and_tank :
    taxableFuelAfterExemptions (exciseExemptionExample true) = 0 ∧
    taxableFuelAfterExemptions ⟨.backup {deliveryExample true with matchingFuelRefundAllowed := true}
      (.farm true true),[]⟩ = 500000 ∧
    taxableFuelAfterExemptions (exciseExemptionExample false) = 0 ∧
    taxableFuelAfterExemptions {exciseExemptionExample false with grounds := [.rail true true true false true]} = 250000 := by decide +kernel
end TaxLaw.StateProcedureLaw
