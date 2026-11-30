import TaxLaw.ContractTaxReserves

namespace TaxLaw.CorporateEarningsLaw

def contractMethodRows (x : ReserveValuation) : List Finding :=
  let p := reservePoint807 x
  let ok := reserveSupported x && x.premiumRequired
  let fixed := ok && x.segregated817.isNone
  let varAccount := ok && x.segregated817.isSome
  let floor := max p.netSurrenderValue (x.segregated817.getD 0)
  let meth := fun (k : ReserveMethod) => amountIf (ok && x.method == k) p.methodReserve
  let amount := amountIf ok
  [centsIf fixed (Insurers.taxReserve p), amountIf fixed p.netSurrenderValue,
   centsIf fixed (Insurers.centTax p.methodReserve 9281), centsIf varAccount (Insurers.taxReserve p),
   amountIf varAccount floor, amountIf varAccount p.netSurrenderValue,
   optionalAmount (x.segregated817.filter (fun _ => ok)),
   centsIf varAccount (Insurers.centTax (p.methodReserve-floor) 9281), amount p.statutoryLimit,
   instructionIf ok "Count each item once when determining reserves.",amount p.methodReserve,
   instructionIf ok "Select the method applicable when determining this reserve.",
   amount p.methodReserve, meth .crvm,meth .carvm,meth .noncancelableHealth,
   amountIf (ok && (x.method == .otherNAIC || x.method == .closestAbsentNAIC)) p.methodReserve,
   meth .otherNAIC,meth .closestAbsentNAIC,
   instructionIf ok "Use the current Commissioners' methods where applicable.",
   meth .crvm,meth .carvm,amount x.netPremiumDeficiency,amount p.statutoryLimit]

def supplementalReserveRows (x : ReserveValuation) : List Finding :=
  let ok := reserveSupported x
  let yes := ok && separateBenefit x
  let modern := yes && x.supplement != .oldTermOrAnnuity
  let d := fun (k : SupplementalBenefit) => centsIf (yes && x.supplement == k) (valuedReserve x)
  let branch := ok && x.foreignBranchOfDomesticLife
  [amountIf ok (surrender807 x),amountIf ok x.surrenderOrPensionFund,amountIf ok x.surrenderPenalty,
   instructionIf (ok && !x.modifiedGuaranteed) "Exclude surrender-date market adjustments.",
   amountIf (ok && x.pension) (surrender807 x),
   centsIf modern (valuedReserve x),instructionIf modern "Value this supplemental benefit as a separate contract.",
   instructionIf modern "Separately identified premium or charge.",
   instructionIf modern "Other benefits' surrender values are unavailable for this benefit.",
   instructionIf modern "Eligible supplemental benefit class.",
   d .guaranteedInsurability,d .accidentalDeathOrDisability,d .conversion,d .disabilityWaiver,d .otherPrescribed,
   instructionIf modern "Supplemental to a contract with a §807(c) reserve.",
   amountIf branch (foreignReserveFloor x),
   instructionIf branch "Issued through the domestic life company's foreign branch.",
   instructionIf (branch && x.localResidentCovered) "Life or health of a local resident.",
   instructionIf (branch && x.branchRequiredAtStart) "Local law required a branch at entry.",
   instructionIf (branch && x.noncontiguous) "Noncontiguous foreign country.",
   instructionIf (ok && x.issueYear < 1989) "Check the existing plan and separate benefit provisions.",
   d .oldTermOrAnnuity,
   instructionIf (yes && x.supplement == .oldTermOrAnnuity) "Qualifying term insurance or annuity benefit.",
   instructionIf x.filedBefore1984AndOnFileLocally "Filed before 1984 in one or more states and on file in the appropriate state."]

def changeOfReserveBasis (x : ReserveSheet) :=
  x.newBasisForPriorContracts.map (fun (updated,old) => (old : Int)-updated)
def movementRows (x : ReserveSheet) : List Finding :=
  let ok := sheetSupported x
  let y := x.closing
  let cents := centsIf ok
  let o := bookReserve x.openContract x.opening
  let c := bookReserve x.closeContract y
  let change := annualChange807 x
  let down := ok && change < 0
  let up := ok && change > 0
  let share := 30*(x.taxExemptInterest+policyGrowth x.growth264f)
  let basis := ok && x.newBasisForPriorContracts.isSome
  let adj := moneyOfReserveAdjustment (changeOfReserveBasis x)
  [instructionIf down "Net decrease after proration and §817 adjustment." ++
     reviewIf (!ok) "Reconcile classification, separate benefits, valuation bases, policyholder share and method changes.",
   centsIf down o,centsIf down c,centsIf down share,centsIf down (-change).toNat,
   instructionIf up "Net increase after proration and §817 adjustment.",
   centsIf up c,centsIf up share,centsIf up o,centsIf up change.toNat,
   cents c,cents (valuedReserve x.closeContract),cents (y.unearned+y.unpaidLife+y.unpaidNonlifeDiscounted),
   cents (obligationPV y),cents y.dividendAccumulations,cents (y.advance+y.premiumDeposits),
   cents y.reasonableGroupContingencies,cents (obligationPV y) ++
     instructionIf ok "Use the highest permitted NAIC discount and the surrender floor per contract. Value nonlife unpaid losses under §846."] ++
  contractMethodRows x.closeContract ++ supplementalReserveRows x.closeContract ++
  [instructionIf ok "Use the adjusted balances for both opening and closing.",
   cents (eightyPercentPremium x.opening), cents (eightyPercentPremium y),ratioIf ok 4 5,
   cents y.unearnedAndAdvanceOutside816b1B,
   instructionIf ok "Report opening and closing balances and computation methods as prescribed.",
   insuranceAmount basis adj,centsIf basis ((x.newBasisForPriorContracts.map Prod.fst).getD 0),
   centsIf basis ((x.newBasisForPriorContracts.map Prod.snd).getD 0),
   instructionIf basis "§481 taxable-income adjustment for prior contracts under the consented method change.",
   insuranceAmount (ok && x.remaining481WhenCeasesNextYear.isSome && !x.carryover381c22)
     (moneyOfReserveAdjustment x.remaining481WhenCeasesNextYear)]
where
  moneyOfReserveAdjustment (cents : Option Int) : Rat := ((cents.getD 0 : Int) : Rat)/100

def reserveExample (segregated : Bool) : ReserveSheet :=
  let p : ReserveValuation := {
    method := .crvm,methodPrice := 1300000,surrenderOrPensionFund := 1110000,surrenderPenalty := 10000,
    segregated817 := if segregated then some 700000 else none,statement := 1500000,
    issueYear := 2014,actuarialMethodsAndFactsEstablished := true}
  let other : OtherObligations := {
    unearned := 12500000, premiumDeposits := 5000000,unearnedAndAdvanceOutside816b1B := 12500000}
  {openContract := p,closeContract := {p with methodPrice := 1450000},opening := other,closing := other,
   taxExemptInterest := 13500,growth264f := recentLifeStock.increase264f,
   movementReflected817 := if segregated then 90000 else 0,valuationsDistinctItemsAndDatesVerified := true}
theorem direct_reserves_match_both_life_returns (segregated : Bool) :
    annualChange807 (reserveExample segregated) =
      Insurers.change (Insurers.lifeDemo true 1450000 segregated).lifeBook := by
  cases segregated <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
