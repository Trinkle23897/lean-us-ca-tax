import TaxLaw.InvestmentDisposition

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure InvestmentReview where
  property : RecaptureProperty
  serviceUse : AssetUse
  creditBefore50b : Nat
  regulatedChoice : Option UtilityChoice
  deriving Repr, ToJson, FromJson

def recaptureInstructions (x : RecaptureProperty) : CreditRows :=
  let notice := investmentRecapture x
  let fifths := disposedShare x
  let liability := (notice.map (·.additionalTax)).getD 0
  let ordinary := match x.event with | .disposition _ => true | _ => false
  let (progress,lease) := match x.event with
    | .progressCessation _ b => (true,b)
    | _ => (false,false)
  let excess := match x.event with | .excessProgressOnService => true | _ => false
  let chip := match x.event with | .expansion q => some q | _ => none
  let (death,merger,form) := match x.event with
    | .disposition e | .progressCessation e _ =>
      match e with
      | .deathTransfer => (true,false,false)
      | .section381 => (false,true,false)
      | .mereForm held interest => (false,false,held && interest)
      | .other => (false,false,false)
    | _ => (false,false,false)
  let spouse := match x.event with | .section1041 => true | _ => false
  [[note true "Use Treasury recapture rules for §46 investment property",
    requireReview notice.isNone "Verify civil dates, prior §38 recomputations, §39 lots, passive balances and transfers"],
   [money (notice.isSome && ordinary) liability, note ordinary "Apply the percentage to the aggregate net decrease in allowed credits"],
   [rateWhen (notice.isSome && ordinary) (2000*fifths), countWhen ordinary (anniversaryCount x.placed x.changed)],
   [money (notice.isSome && progress) liability, note progress "Full decrease on loss of future qualification, cancellation or abandonment"],
   [money (notice.isSome && excess) liability, note excess "Recapture excess progress credit at service"],
   [note progress "Sale and leaseback protects only progress eligible to pass through", money (progress && lease) 0],
   [note ordinary "Date unrecaptured progress credits from actual service for subsequent cessation"],
   [note (progress || excess) "Similar progress rules for §§48,48A,48B,48C,48D,48E"],
   [money (notice.isSome && chip.isSome) liability, note chip.isSome "Full decrease for applicable §48D transactions before the tenth anniversary"],
   [money (chip.any curedDeal) 0, note chip.isSome "Cessation or abandonment within 45 days of determination and notice must satisfy Treasury"],
   [note chip.isSome "Apply Treasury implementing and anti-avoidance guidance"],
   [note true "Ten-year payment-based recapture of §48E cannot attach to a 2025 specified taxpayer"],
   [note true "Applicable payments are defined in §7701(a)(51)(D)(i)(II)"],
   [note true "Requires a §48E(a) credit allowed for a tax year starting after July 4, 2027"],
   [money notice.isSome ((notice.map (·.carryReduction)).getD 0), note notice.isSome "Adjust §39 carries for applicable events"],
   [note (death || merger) "Death and §381 exceptions apply to ordinary and progress recapture"],
   [money death 0],
   [money merger 0],
   [money form 0, note form "Continuing investment use and retained substantial interest prevent cessation"],
   [note (codeForBasis x.kind).isSome "Property eligible for an investment credit"],
   [note spouse "§1041(a) transfer"],
   [money spouse 0],
   [note spouse "Transferee takes transferor treatment and remaining recapture exposure"],
   [note (liability > 0) "Additional tax cannot raise any credit limitation"],
   [note chip.isSome "Apply the transaction and semiconductor definitions"],
   [note (chip.any applicableDeal) "Significant material capacity expansion in China or a foreign country of concern"],
   [money (chip.any (·.primarilyLegacyChips)) 0],
   [note (chip.any (·.allowed48dPriorYear)) "Taxpayer allowed §48D(a) in an earlier tax year"]]

def investmentUseRules (q : InvestmentReview) : CreditRows :=
  let x := q.property
  let k := x.kind
  let p := q.serviceUse
  let percent := usePercent k p
  let entitled := DRD.ratio (percent.getD 0) 10000 q.creditBefore50b
  let half := energyHalf k
  let government := p.user == .government
  let foreignUser := p.user == .coveredForeign
  let exempt := match p.user with | .exempt .. => true | _ => false
  let full := percent.isSome
  let short := p.leased && p.termUnderSixMonths168i3
  let rehab := k == .rehab
  let notice := investmentRecapture x
  let basis := (notice.map (·.basisRestoredBeforeEvent)).getD 0
  let utility := q.regulatedChoice
  [[money full entitled, requireReview (!full) "Check mixed and special use, leasing, and any §6417(d) election"],
   [money (!permittedLocation p) 0],
   [note p.foreignException168g4 "§168(g)(4) property exempted from the predominant foreign use bar"],
   [money (!permittedLodging k p) 0],
   [note (p.lodging == .publicNonlodging) "Commercial nonlodging available equally to the public"],
   [note (p.lodging == .transientHotel) "Hotel or motel predominantly serving transient lodgers"],
   [note rehab "Certified historic structure to extent of qualified rehabilitation costs"],
   [note (p.energyProperty || k == .energy) "Energy property outside lodging bar"],
   [rateWhen (exempt && full) (percent.getD 0),
    note exempt "Test predominant §511 trade, debt-financed §514(a) proportion and lease exceptions. §521 cooperatives excepted"],
   [note (government || foreignUser) "Governmental or specified foreign use"],
   [money (government && !short && !(rehab && p.leased)) 0],
   [money (foreignUser && !short && !(rehab && p.leased)) 0, note foreignUser "§168(h)(2)(A)(iii) after (B), with (C) foreign person or entity"],
   [note short "Lease term under six months as measured under §168(i)(3)"],
   [note (rehab && p.leased && (government || foreignUser)) "Government or foreign lease excepted for rehabilitation"],
   [note true "Apply rules similar to §168(h)(5)–(6) to entity and mixed use"],
   [note true "Apply further §168(h) special rules"],
   [money full (Incentives.basisPart half entitled), note true "Decrease basis by the credit determined, including deferred use"],
   [money notice.isSome basis, note notice.isSome "Restore basis immediately before the recapture event"],
   [note half "Energy and clean electricity investment credits have special basis treatment"],
   [rateWhen half 5000],
   [money (half && notice.isSome) basis, rateWhen half 5000],
   [money half 0, note half "No reduction of §42 eligible basis"],
   [note full "Treat basis reduction as depreciation for §§1245 and 1250"],
   [note full "Ignore the reduction in computing hypothetical straight-line depreciation under §1250(b)"],
   [note true "Adjust equity interests for entity-level property basis changes"],
   [note true "Adjust the partner's outside basis"],
   [note true "Adjust S corporation stock basis"],
   [note true "Reflect both reduction and restoration in the corresponding interests"]] ++
  [[note true "Apply similar legacy rules in effect just before enactment of the 1990 Revenue Reconciliation Act"],
   [note true "Former §46(e) limitations for certain persons"],
   [note (utility.any disregardRegulatedLimit) "Storage election removes former §46(f) regulated-company limit"],
   [note (utility.any (·.legallyProhibited)) "Government or regulator prohibition prevents election"],
   [note utility.isSome "Timely separate election by extended due date for the service year. Revocation requires consent"],
   [note (utility.any (·.maximumCapacityKWh ≤ 500)) "Storage capacity of 500 kWh or less is ineligible"],
   [note true "Former §46(h) cooperatives"],
   [note true "Former §48(b)(2),(3) sale and leaseback"],
   [note true "Former §48(d) lease pass-through"],
   [note true "Former §48(f) estates and trusts"],
   [note true "Former §48(r) specified §501(d) organizations"],
   [note true "Former §46(e)(1)(A),(2)(A),(4) expired. Electing REIT's transferred property exempt from (1)(B),(2)(B)"],
   [note true "For §§50 and 168 ownership of §48(a)(3)(A)(vii) equipment disregards ready usability by others"]]

end TaxLaw.BusinessCreditsLaw
