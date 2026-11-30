import TaxLaw.FoundationConnections

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open CharityDuty (Investment)

structure FoundationDisposition where
  proceeds : Nat
  costBasis : Nat
  basisByContinuousHoldingAt1969YearEnd : Option Nat := none
  includedInUBIT : Bool := false
  exemptUseFullYearAndImmediateQualifiedExchange : Bool := false
  deriving Repr, ToJson, FromJson

def FoundationDisposition.gainBasis (p : FoundationDisposition) :=
  max p.costBasis (p.basisByContinuousHoldingAt1969YearEnd.getD 0)

def FoundationDisposition.recognized (p : FoundationDisposition) : Int :=
  if p.includedInUBIT || p.exemptUseFullYearAndImmediateQualifiedExchange then 0
  else Int.ofNat (p.proceeds-p.gainBasis) - Int.ofNat (p.costBasis-p.proceeds)

structure FoundationBoard where
  members : List FoundationPerson
  officers : List FoundationPerson
  broadlyRepresentative : Bool
  deriving Repr, ToJson, FromJson

def FoundationBoard.independentBP (b : FoundationBoard) :=
  if !b.broadlyRepresentative || b.members.isEmpty then 0
  else 10000*(b.members.filter (fun m => !m.boardDisqualified)).length/b.members.length

structure ForeignOrganization where
  prohibitedAfter1969Under6684Or507Except4942e : Bool := false
  notifiedAndPublished : Option Date := none
  renewedClaimApprovedEffectiveYear : Option Nat := none
  giftDate : Option Date := none
  deriving Repr, ToJson, FromJson

structure FoundationInterest where
  foreign : Option ForeignOrganization := none
  substantiallyAllSupportForeign : Bool := false
  otherwiseExempt501a : Bool := true
  grossInvestment : Nat
  included511 : Nat := 0
  interest103 : Nat := 0
  grossUSSourcesAfterExclusions : Nat
  incomeTaxIfExempt : Nat := 0
  subtitleTax : Nat := 0
  sales : List FoundationDisposition := []
  ordinaryInvestmentCosts : Nat
  straightLine : Nat := 0
  costDepletion : Nat := 0
  allocatedToTaxFreeIncome : Nat := 0
  operating4942j3 : Bool := false
  publicSupportYears : Nat := 0
  statutoryPublicSupportTransition : Bool := false
  boardsOverWholeYear : List FoundationBoard := []
  inspectBoardMember : Option FoundationPerson := none
  deriving Repr, ToJson, FromJson

namespace FoundationInvestmentInstances
deriving instance DecidableEq for CharityDuty.Investment
end FoundationInvestmentInstances

structure InvestmentResult where
  amounts : Investment
  netInvestment : Nat
  investmentLevy : Nat
  otherChapter42GenerallyExcluded : Bool
  exemptionDenied : Bool
  donorBar4948 : Bool
  deriving Repr, DecidableEq, ToJson

def foundationInterest (q : FoundationInterest) : Option InvestmentResult := do
  let gross := q.grossInvestment-q.included511-q.interest103
  let totalCost := q.ordinaryInvestmentCosts+q.straightLine+q.costDepletion
  let netCapital := (q.sales.map (·.recognized)).sum
  let publicYears := if q.statutoryPublicSupportTransition then max 10 q.publicSupportYears else q.publicSupportYears
  let board := q.boardsOverWholeYear
  let independent := if board.isEmpty then 0 else (board.map (·.independentBP)).foldl min 10000
  let officers := board.all (fun b => !b.officers.any (·.boardDisqualified))
  let supported := q.foreign.isSome && q.substantiallyAllSupportForeign
  let f := q.foreign.getD {}
  let known := f.notifiedAndPublished
  let claim := f.renewedClaimApprovedEffectiveYear
  guard (q.included511+q.interest103≤q.grossInvestment && q.grossUSSourcesAfterExclusions≤gross &&
    q.allocatedToTaxFreeIncome≤totalCost && known.all Date.valid && f.giftDate.all Date.valid2025 &&
    claim.all (fun y => known.any (fun n => y≥n.year+2)))
  let denied := supported && f.prohibitedAfter1969Under6684Or507Except4942e &&
    known.any (fun n => n.year≤2025) && claim.all (·>2025)
  let blocked := denied && f.giftDate.any (fun d => known.any (fun n => n.stamp<d.stamp))
  let i : Investment :=
    ⟨q.foreign.isNone,q.otherwiseExempt501a && !denied,q.incomeTaxIfExempt,q.subtitleTax,
      gross,q.grossUSSourcesAfterExclusions,netCapital,totalCost-q.allocatedToTaxFreeIncome,
      q.operating4942j3,publicYears,independent,officers,supported⟩
  return ⟨i,CharityDuty.netInvestment i,CharityDuty.foundationTax i,supported,denied,blocked⟩

def foundationNetRows (x : FoundationInterest) : TradeRows :=
  let r := (foundationInterest x).filter (·.amounts.domestic)
  let i := r.map (·.amounts)
  let ok := r.isSome
  let ordinary := i.any (·.exempt501a)
  let operations := i.any CharityDuty.exemptOperating
  let tax := (r.map (·.investmentLevy)).getD 0
  let costs := valueIf ok ((i.map (·.ordinaryNecessaryCosts)).getD 0 : Nat)
  let capital := (i.map (·.netCapitalNoCarries)).getD 0
  let years := countIf ok ((i.map (·.yearsPublicOrEarlierException)).getD 0)
  let board := ratioIf ok ((i.map (·.independentShareOfBroadBoardBP)).getD 0 : Nat) 10000
  let q := x.inspectBoardMember.getD {}
  let sub := traceIf q.substantialUnder507 "Section 507(d)(2) contributor"
  let owner := fun t => ratioIf (q.kindOfInterest==t && q.ownerOfSubstantialInterestBP>2000)
    q.ownerOfSubstantialInterestBP 10000
  let related := traceIf (!q.familyLinkedOnlyToManager && CharityDuty.family q.familyLink) "Covered family"
  [[valueIf ordinary tax],[valueIf (ok && !ordinary) tax],
   [valueIf (ok && !ordinary) (((i.map CharityDuty.ordinary139).getD 0)+x.incomeTaxIfExempt : Nat)],
   [valueIf (ok && !ordinary) x.subtitleTax],[valueIf ok ((r.map (·.netInvestment)).getD 0 : Nat)],
   [valueIf ok ((i.map (·.grossInvestmentNotIn511)).getD 0 : Nat)],[costs],[costs],
   [valueIf ok x.straightLine],[valueIf ok x.costDepletion],[valueIf ok capital],
   [countIf ok (x.sales.filter (·.includedInUBIT)).length],
   [valueIf ok ((x.sales.map (·.gainBasis)).sum : Nat)],[valueIf ok capital.toNat],
   [countIf ok (x.sales.filter (·.exemptUseFullYearAndImmediateQualifiedExchange)).length],
   [valueIf ok x.interest103,valueIf ok x.allocatedToTaxFreeIncome],
   [valueIf operations 0],[traceIf operations "Exempt operating foundation"],
   [traceIf x.operating4942j3 "Operating foundation"],[years],[board],[board],
   [traceIf (ok && !x.boardsOverWholeYear.isEmpty && x.boardsOverWholeYear.all (·.broadlyRepresentative)) "Broad board"],
   [traceIf (i.any (·.noDisqualifiedOfficer)) "No disqualified officer"],[years],[years],
   [traceIf q.boardDisqualified "Disqualified for board test"],[sub],[owner q.kindOfInterest],
   [owner .votes],[owner .profits],[owner .beneficial],[owner q.kindOfInterest],[related],[sub],[related],
   [checkIf x.inspectBoardMember.isSome "Constructive ownership under 4946"]]

def foreignFoundationRows (x : FoundationInterest) : TradeRows :=
  let r := (foundationInterest x).filter (fun a => !a.amounts.domestic)
  let q := x.foreign.getD {}
  let special := r.any (·.otherChapter42GenerallyExcluded)
  let denied := traceIf (r.any (·.exemptionDenied)) "501(a) exemption denied"
  let notice := q.notifiedAndPublished
  let bar := traceIf (r.any (·.donorBar4948)) "No deduction for gift or bequest"
  [[valueIf r.isSome ((r.map (·.investmentLevy)).getD 0 : Nat)],
   [traceIf special "507, 508 and other chapter 42 provisions excluded"],
   [denied],[traceIf (special && q.prohibitedAfter1969Under6684Or507Except4942e) "Prohibited transaction"],
   [dateIf (special && notice.isSome) (notice.getD ⟨0,0,0⟩)],
   [countIf (special && notice.isSome) (((notice.map (·.year)).getD 0)+2)],[bar],[bar],[denied]]

def endowedFoundation : FoundationInterest := {
  grossInvestment := 550000,grossUSSourcesAfterExclusions := 500000,
  sales := [⟨50000,100000,none,false,false⟩],ordinaryInvestmentCosts := 50000,
  publicSupportYears := 10,inspectBoardMember := some (ownerPerson 2001),
  boardsOverWholeYear := [⟨[ownerPerson 2000,ownerPerson 2000,ownerPerson 2000,ownerPerson 2001],[],true⟩]}

def priorForeignWarning (renew : Bool) : FoundationInterest :=
  {endowedFoundation with
    substantiallyAllSupportForeign := true,
    foreign := some ⟨true,some ⟨2023,10,1⟩,if renew then some 2025 else none,some ⟨2025,1,1⟩⟩}

theorem legacy_gain_basis_does_not_create_loss :
    (FoundationDisposition.mk 60 50 (some 100) false false).recognized = 0 := by decide +kernel

theorem special_board_at_three_quarters :
    (foundationInterest {endowedFoundation with operating4942j3 := true}).map (·.investmentLevy) = some 0 ∧
    (foundationInterest endowedFoundation).map (·.investmentLevy) = some 6950 := by decide +kernel

theorem foreign_renewal_affects_gift_not_gross_tax :
    (foundationInterest (priorForeignWarning true)).map (fun r => (r.donorBar4948,r.investmentLevy)) =
      some (false,20000) ∧
    (foundationInterest (priorForeignWarning false)).map (·.donorBar4948) = some true := by decide +kernel

end TaxLaw.BusinessCreditsLaw
