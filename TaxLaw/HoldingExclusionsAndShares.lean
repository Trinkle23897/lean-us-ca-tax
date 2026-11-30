import TaxLaw.HoldingCompanyMembership

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def lenderCategory : Company542 → Option LenderAccounts
  | .lender b => some b | _ => none
def companyName542 : Company542 → String
  | .exempt => "501" | .bankOrBuildingLoan => "581" | .life => "life" | .surety => "surety"
  | .foreign => "foreign" | .lender _ => "lender" | .sbic .. => "sbic" | .title11 _ => "court" | .ordinary => ""
def exclusions542 (c : Company542) : List Finding :=
  let exempt := companyExcluded542 c == some true
  let which := fun k => instructionIf (exempt && companyName542 c == k) "Exclude from personal holding company status."
  let accounts := lenderCategory c
  let b := accounts.getD ⟨[],0,0,0,0,0,0,[],false⟩
  let valid := accounts.isSome && (qualifiedLender542 b).isSome
  let d := lenderTest542 b
  let active := d.eligibleDirectOperatingIncome
  let activeTest := valid && b.ordinaryGross > 0 && 5*active ≥ 3*b.ordinaryGross
  let lawful := if activeTest then d.lawfulFromQualifiedAffiliatesIncluded else 0
  let deduction := d.directlyAllocable162or404-d.shareholderAndFamilyServiceCompensation
  let loans := b.items.filter (fun p => (business542 p).loanPurchaseDiscount)
  let amount := fun (ps : List FinancingItem) => amountIf valid ((ps.map (·.directlyEarned)).sum)
  let kind := fun k => amount (b.items.filter (fun p => eligibleWork542 p && p.kind == k))
  let long := loans.filter (fun p => p.remainingMonths+p.borrowerExtension > 144)
  let credit := fun (p : FinancingItem) => p.creditOnDemandUpToLimit && p.repayableInFullOrByInstallments
  [instructionIf exempt "Apply subsection (c).",which "501",which "581",which "life",which "surety",
   which "foreign",which "lender",amountIf valid active,
   amountIf valid (d.holdingIncludingSpecifiedGrossExceptActivity-lawful),
   amountIf valid (deduction+d.directUse167And164RealPropertyTax),
   shareIf valid (15*min 500000 active) 100,shareIf valid (5*(active-500000)) 100,
   amountIf valid d.peakPrincipalToAnyTenPercentShareholder,which "sbic",which "court",
   amountIf valid active, kind .loan,kind .purchaseOrDiscount,kind .ownService,kind .affiliatedService,
   amount (b.items.filter (fun p => !eligibleWork542 p)),amount long,
   amount (long.filter (·.securedByQualifyingGoodsOrServicesTransaction)),amount (long.filter credit),
   amount (loans.filter (·.registeredOrCouponSeriesUnderIndenture)),
   amount (loans.filter (fun p => p.borrowerExtension > 0)),
   amount (loans.filter credit),amount (loans.filter (·.creditOnDemandUpToLimit)),
   amount (loans.filter (·.repayableInFullOrByInstallments)),
   amountIf valid (deduction+d.directUse167And164RealPropertyTax),
   amountIf valid deduction, amountIf valid d.directUse167And164RealPropertyTax,amountIf activeTest lawful]
def corporateGroupRows (g : CompanyGroup542) : List Finding :=
  let q := toGroup542 g
  let ok := BarrierLaw.membersComplete q
  let group := ok && BarrierLaw.testGroup q
  let status := groupStatus542 g
  let phc := status.any Prod.snd
  let w := firstWitness {g.shares with adverseIncomeEffect := true}
  let members := q.own :: q.others
  let outside := members.filter (fun m => m.externalGross > 0 && 10*m.externalGross ≥ m.adjustedGross)
  let passive := outside.filter (fun m => 5*m.personalOfExternal ≥ 4*m.externalGross)
  let payments := (g.tested :: g.otherMembers).flatMap (·.dividendsToCommonParent)
  let test := ok && g.consolidatedFiledOrDue
  let pay := fun (f : ToCommonParent → Bool) => amountIf test (((payments.filter f).map (·.dividend)).sum)
  [[clause phc False (.instruction "Personal holding company."),
    clause (status.isSome ∧ ¬phc) False (.instruction "Personal holding company test fails."),
    clause status.isNone False (.review "Check consolidation, passive categories, ownership evidence and exclusions.")],
   [clause ok False (.dollars (if group then q.consolidatedGross else q.ownGrossIfSeparate)),
    clause ok False (.dollars (if group then q.consolidatedPersonal else q.ownPersonal))],
   [clause (phc ∧ w.isSome) False (.date ((w.map (·.asOf)).getD g.shares.closes))],
   instructionIf group "Use the consolidated income tests for all members.",
   instructionIf (test && !passive.isEmpty) "Apply separate income tests.",
   instructionIf (test && !outside.isEmpty) "A member earns at least ten percent externally.",
   instructionIf (test && !passive.isEmpty) "At least eighty percent of that member's external amount is passive.",
   instructionIf test "Recompute §543 on external gross alone.",
   instructionIf (test && members.any (·.excludedFromPHC)) "A subsection (c) member requires separate tests.",
   pay moreThanHalfParent,pay (fun p => p.voteDirectOrIndirectBP > 5000),pay (fun p => !p.payerPHCInPayoutYear),
   amountIf test g.life801OnlyExcludedBy1504b2] ++ exclusions542 g.tested.business
def ownershipRows544 (r : OwnershipReview) : List Finding :=
  let ok := registerReady r
  let hit := ok && (firstWitness r).isSome
  let w := (firstWitness r).getD ⟨r.opens,false,none,0,1⟩
  let attributed := hit && w.constructive
  let converted := hit && w.throughConversion.isSome
  let phc := r.purpose == .concentrated
  let use := fun k => converted && r.purpose == k
  [[clause hit False (.instruction s!"Qualifying contemporaneous value {w.held}/{w.total}."),
    clause (conclusion544 r = some false) False (.instruction "No qualifying holding."),
    clause (conclusion544 r).isNone False (.review "Check completeness, proper attribution, adverse effect and values.")],
   instructionIf ok "Trace entity ownership in proportion to beneficial interests.",
   instructionIf attributed "Include the specified family and partner holdings.",
   instructionIf attributed "Count options, including successive options.",
   instructionIf attributed "Use adverse attribution.",
   instructionIf (attributed && phc) "Concentration produces PHC status.",
   instructionIf (attributed && !phc) "Attribution includes the specified income.",
   instructionIf attributed "Retrace entity and option ownership, but stop repeated family or partner attribution.",
   instructionIf attributed "An option takes priority over family or partner attribution.",
   [clause converted False (.date (w.throughConversion.getD r.closes))],
   instructionIf (use .concentrated) "Convertible inclusion produces PHC status.",
   instructionIf (use .namedPerformer) "Include §543(a)(7) income.",
   instructionIf (use .shareholderUse) "Include §543(a)(6) income.",
   instructionIf (use .copyrightAny || use .copyrightOverTen) "Include §543(a)(4) income.",
   instructionIf converted "Include every class through the selected conversion date."]

inductive CloselyHeldCase where
  | grouped542 (g : CompanyGroup542) | traced544 (r : OwnershipReview)
  deriving Repr, FromJson, ToJson
def closeCompanyPlan : CloselyHeldCase → Plan Effect
  | .grouped542 g => ⟨"US:542",corporateGroupRows g⟩
  | .traced544 x => ⟨"US:544",ownershipRows544 x⟩
abbrev holdingsAndGroupRule := readPlan closeCompanyPlan
theorem holdingsAndGroup_cases (k : String) (q : CloselyHeldCase) (v : Judgments Effect) :
    resolve (holdingsAndGroupRule k) q = some v ↔ permits (holdingsAndGroupRule k) q v :=
  prescribed_effect _ _ _

-- Use a threshold witness in the existing standalone annual tax
-- entry point. Constructive ownership affects only the stock test
-- there. The §543 income and company exclusions are independent.
structure CompanyRegisterYear where
  year : AnnualCompany
  shares : OwnershipReview
  deriving Repr, FromJson, ToJson
def fromRegister (x : CompanyRegisterYear) : Option AnnualTax := do
  let r := {x.shares with adverseIncomeEffect := true}
  guard (r.purpose == .concentrated && r.opens == x.year.dividends.starts && r.closes == x.year.dividends.closes)
  let close ← conclusion544 r
  let w := (firstWitness r).getD ⟨r.opens,false,none,0,1⟩
  calculateCompany {x.year with maxFiveAttributedInLastHalf := if close then w.held else 0,totalValueAtPeak := w.total}
def closeTaxRule (k : String) (q : CompanyRegisterYear) : Option (Resolution AnnualTax) :=
  if ["US:541","US:542","US:543","US:544"].contains k then (fromRegister q).map fun r => .onlyWhen true r r else none
theorem closeTax_cases (k : String) (q : CompanyRegisterYear) (v : AnnualTax) :
    resolve (closeTaxRule k) q = some v ↔ permits (closeTaxRule k) q v :=
  prescribed_effect _ _ _
def ownerTurnover (early : Bool) : CompanyRegisterYear := ⟨rentCompany 16 false,registerExample early⟩
set_option maxRecDepth 50000 in
theorem simultaneous_last_half :
    (fromRegister (ownerTurnover true)).map (·.surtaxCents) = some 0 ∧
    (fromRegister (ownerTurnover false)).map (·.surtaxCents) = some 920320 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
