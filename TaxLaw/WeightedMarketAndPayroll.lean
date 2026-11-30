import TaxLaw.InterstateStatutoryConstruction
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw
open Multistate (Pay WhereSold)

def apportionedOnly (f : FactorItem) : List Finding :=
  let adjusted := stripItem f
  let r := adjusted.getD ⟨0,0⟩
  let n := f.attributableToUnapportionedIncomeOrLoss
  let why := match f.reason with
    | .exclusion => "Excluded." | .deduction => "Deducted." | .exemption => "Exempt."
    | .elimination => "Eliminated." | .nonrecognition => "Unrecognized." | .other => "Otherwise outside net income."
  [instructionIf true "Apply the legislative findings.",
   countIf true 1966,
   instructionIf true "UDITPA covers allocation and apportionment across jurisdictions.",
   dateIf true ⟨2006,4,28⟩,instructionIf true "Apply FTB Legal Ruling 2006-1 under the Corporation Tax Law.",
   instructionIf true "Declaratory of existing law.",
   instructionIf true "Apply even to a former formula.",
   countIf adjusted.isSome r.here ++ countIf adjusted.isSome r.total ++
     reviewIf adjusted.isNone "Unequal geography or exclusion exceeds factor.",
   instructionIf (n.total > 0) why ++ countIf adjusted.isSome n.here ++ countIf adjusted.isSome n.total,
   instructionIf true "FTB may issue implementing regulations.",
   instructionIf true "APA exemption covers FTB regulations and other guidance here.",
   instructionIf true "Taxable years before, on or after the effective date."]

def localPayrollRows (p : Pay) : List Finding :=
  let multistate := p.workedHere && p.workedOutside
  let b := Multistate.workBase p
  [amountIf true (if Multistate.paidHere p then p.amount else 0),
   amountIf (p.workedHere && !p.workedOutside) p.amount,
   amountIf (multistate && p.outsideIncidental) p.amount,
   amountIf (multistate && (b == .here || (b != .otherWorkedState && p.residesHere))) p.amount]

def goodsShippedRows (p : Nat × Shipment) : List Finding :=
  let s := p.2
  let finnigan := p.1 ≥ 2011
  let loc := location s
  let here := if finnigan then loc.2 else loc.1
  let taxed := s.sellerTaxableAtDestination || (finnigan && s.otherMemberTaxableAtDestination)
  [instructionIf here "California tangible sale." ++ instructionIf (!here) "Outside California.",
   instructionIf (!s.usGovernment && s.deliveredHere) "Destination controls regardless of FOB terms.",
   instructionIf (s.shippedFromHere && (s.usGovernment || !taxed)) "Origin controls.",
   instructionIf (finnigan && here) "Group numerator regardless of this seller's own nexus." ++
     instructionIf (finnigan && !here && s.otherMemberTaxableAtDestination) "No throwback. Another member is taxable there.",
   instructionIf true "FTB may issue implementing regulations."]

/-- Splitting the receipts by location allows partially enjoyed services and intangibles. -/
def marketRowNumber : WhereSold → Nat
  | .goods .. => 0 | .service _ => 1 | .intangible _ | .marketable _ => 2
  | .realEstate _ => 3 | .rentedTangible _ => 4

def marketShares (t : Nat × List (WhereSold × Nat)) : List Finding :=
  let a := fun (i : Nat) (here : Bool) =>
    (t.2.map fun (z : WhereSold × Nat) =>
      if marketRowNumber z.1 == i && (!here || marketLocation (t.1,z.1) == some true)
      then z.2 else 0).sum
  let claim := fun (i : Nat) =>
    amountIf (t.1 ≥ 2013 && a i false > 0) (a i true)
  [instructionIf (t.1 ≥ 2013) "Use the market, subject to the network override, for non-goods receipts." ++
     reviewIf (a 0 false > 0) "Assign goods under §25135.",
   claim 1,claim 2 ++ instructionIf (t.1 ≥ 2013 && a 2 false > 0) "Use customer location for marketable securities.",
   claim 3,claim 4,instructionIf true "FTB may issue regulations."]

def serviceInTwoMarkets : Nat × List (WhereSold × Nat) :=
  (2025,[(.service true,20000),(.service false,42000),(.marketable true,8000)])

def networkShareRows (x : CableNetwork) : List Finding :=
  let r := cableSale x
  let ok := r.isSome
  let ans := r.getD ⟨false,⟨0,0⟩,1⟩
  let sales := fun (b : Bool) => shareIf (ok && b) ans.sales.here ans.unitsPerDollar ++
    shareIf (ok && b) ans.sales.total ans.unitsPerDollar
  let gross := receipts2006 x false
  let cable := receipts2006 x true
  let invest := investments x
  let enough := 250000000*x.commonUnit ≤ invest
  let group := ok && enough && gross < 2*cable
  let member := group && x.combinedMemberApportionedBySales
  let dollars := fun (n : Nat) => shareIf ok n x.commonUnit
  let cost := fun (part : NetworkEntity → Nat) =>
    dollars ((x.contributions.map fun m => if m.wholeMemberOrQualifiedPartnership && m.memberNow
      then part m * m.interestUnits else 0).sum)
  let partners := x.contributions.filter (fun m => m.interestUnits < x.commonUnit)
  [instructionIf member "Qualified member using §25128.7." ++
     reviewIf (x.year >= 2013 && !ok) "Check common units, ownership, and gross and cable receipts.",
   sales ans.half ++ instructionIf ans.half "Only the California numerator is halved.",
   sales (member && !ans.half && !Multistate.physical x.sale.route),
   instructionIf ok "Apply statutory group definitions.",
   instructionIf member "Member under regulation §25106.5(b)(10).",
   instructionIf group "Both qualified group tests met.",
   instructionIf (ok && enough) "Investment requirement met.",
   ratioIf (ok && gross > 0) cable gross,
   dollars gross ++ dollars cable,
   dollars (((x.contributions.filter (fun m => m.memberNow && !m.member2006)).map (amount2006 false)).sum),
   dollars ((partners.map (amount2006 false)).sum),
   instructionIf x.providesVideoCableVoiceOrData "Video, cable, voice or data on a §5830 network.",
   instructionIf ok "Exclude intragroup transactions after limiting the group under §25110.",
   amountIf ok 250000000 ++ instructionIf ok "Measure in the calendar year containing the taxable year's start.",
   dollars invest,cost (·.CAbenefitQualifiedOther),cost (·.placedInServiceCAThisCalendarYear),
   cost (·.eligibleLocalIndependentContractors),dollars ((partners.map expendituresCA).sum),
   ratioIf ok x.interestInSale x.commonUnit ++
     instructionIf ok "Partnership income and factors must enter the member's return. Count only the interest.",
   instructionIf (member && x.premisesEquipment) "Exclude customer premises equipment from the reduction." ++
     sales ans.half,
   instructionIf ok "Interpret partnership sales consistently with regulation §25137-1(f)(3)."]

def alternativeAssignment (p : EquitableRequest) : List Finding :=
  let yes := (proposedMethod p).isSome
  let apply := fun k => yes && p.substitute == k
  [instructionIf yes ("Taxpayer may petition or FTB may require relief for " ++ p.wholeOrSelectedPart.getD "all business"),
   instructionIf (apply .separateAccounts) "Use separate accounting.",
   instructionIf (apply .removeFactors) "Exclude one or more factors.",
   instructionIf (apply .additionalFactors) "Add fairly representative factors.",
   instructionIf (apply .otherEquitable) "Use an equitable alternative."]

theorem changed_investment_preserves_denominator :
    ((cableSale (networkExample 100000000)).map (fun z => (z.sales.here,z.sales.total,z.unitsPerDollar))) =
      some (101,202,4) ∧
    ((cableSale (networkExample 99999999)).map (fun z => (z.sales.here,z.sales.total,z.unitsPerDollar))) =
      some (202,202,4) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
