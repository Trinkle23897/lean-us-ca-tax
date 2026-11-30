import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.CreditsOfAnAlien
import TaxLaw.PropertyInATerritory
import TaxLaw.PublicPayAndAward
import TaxLaw.SpousesApart

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure PossessionIncome where
  days : International.IslandYear
  place : International.Possession
  position : International.Position8898
  eligibleTerritoryOnly : Nat
  connectedOnly : Nat
  salaryUSGovernment : Nat
  worldwideGross : Nat
  deniedExpenses : Nat
  deniedCredit : Nat
  priorYearsResidence : Nat
  eligiblePuertoBeforeMove : Nat
  allYear : Bool
  usCitizen : Bool
  changesFromPR : Bool
  priorTransitionNoticeRequired : Bool
  deriving Repr, ToJson, FromJson

structure IslandResidentForVI where
  agiIgnoringCommunity : Int
  fullYearResident : Bool
  citizenOrUSResidentOther : Bool
  deriving Repr, ToJson, FromJson

structure VirginFiling where
  self : IslandResidentForVI
  spouse : Option IslandResidentForVI
  division : International.ToUSVI
  reportedGross : Nat
  viSourceOrConnectedIncome : Bool
  identifiesSources : Bool
  paidInFull : Bool
  deriving Repr, ToJson, FromJson
structure PossessionBalance where
  resident : Bool
  alienUnderOne : Bool
  form8898 : Bool
  reference : Nat
  excluded : Nat
  remains : Nat
  deniedExpenses : Nat
  deniedCredit : Nat
  deriving Repr, DecidableEq, ToJson

structure DivisionReturn where
  filesUS : Bool
  filesVI : Bool
  excluded : Nat
  toIslands : Option International.DistributionVI
  deriving Repr, DecidableEq, ToJson

def islandResidence (q : PossessionIncome) : Option PossessionBalance := do
  let t := q.days
  guard (t.usDays ≤ 365 && t.islandDays ≤ 365 && t.islandDays2024 ≤ 366 && t.islandDays2023 ≤ 365 &&
    q.eligibleTerritoryOnly+q.connectedOnly+q.salaryUSGovernment ≤ q.worldwideGross)
  let resident := q.allYear && International.ordinaryIsland t
  let departed := q.usCitizen && q.changesFromPR && q.priorYearsResidence ≥ 2
  let income := International.islandEarnings ⟨q.place,resident,q.place == .samoa,departed,
    q.eligibleTerritoryOnly,q.eligiblePuertoBeforeMove,q.connectedOnly,q.salaryUSGovernment⟩
  let ordinary := !q.usCitizen && resident && q.place != .virginIslands
  return ⟨resident,ordinary,International.report8898 q.worldwideGross q.position,
    if q.place == .virginIslands then 932 else if q.place == .puertoRico then 933 else 931,
    income,q.worldwideGross-income,if income > 0 then q.deniedExpenses else 0,
    if income > 0 then q.deniedCredit else 0⟩

def leadSpouseVI (x : VirginFiling) : Option IslandResidentForVI :=
  match x.spouse with
  | none => some x.self
  | some s =>
    if s.agiIgnoringCommunity > x.self.agiIgnoringCommunity then some s
    else if s.agiIgnoringCommunity < x.self.agiIgnoringCommunity ||
      (s.fullYearResident == x.self.fullYearResident && s.citizenOrUSResidentOther == x.self.citizenOrUSResidentOther)
    then some x.self else none

def liveAndWorkVI (x : VirginFiling) : Option DivisionReturn := do
  let lead ← leadSpouseVI x
  if lead.fullYearResident then
    let released := x.identifiesSources && x.paidInFull
    return ⟨!released,true,if released then x.reportedGross else 0,none⟩
  let q := x.division
  guard (lead.citizenOrUSResidentOther && x.viSourceOrConnectedIncome &&
    q.worldwideAGI > 0 && q.viAGI ≤ q.worldwideAGI && q.notToBeAllocated32 ≤ q.totalTax)
  return ⟨true,true,0,some (International.payVI q)⟩

def receiptExemption : International.AlienExclusion → Nat
  | .internationalTraffic true => 1
  | .temporaryForeignEmployer true => 2
  | .eligiblePacificEH => 3
  | .lawfulOffshoreParimutuel => 4
  | _ => 0

def communitySource : OrdinaryBase.DerivedFrom → Nat
  | .personalServices911d2 _ => 1
  | .oneBusiness _ | .jointBusiness _ | .partnershipOrdinary _ => 2
  | .separateProperty _ => 3
  | .residual => 4

structure AlienPersonalFlows where
  memberOfActiveUSPartnership : Bool := false
  activeEstateOrTrustBeneficiary : Bool := false
  nra : Bool
  foreignFirm : Bool
  amounts : List International.AlienAmount
  benefits : RealEstateLaw.AlienBenefits
  basket : Option RealEstateLaw.ForeignBasket := none
  community : Option ReceiptsLaw.CommunityIncome := none
  diplomat : Option Fringe.ForeignOfficial := none
  island : Option PossessionIncome := none
  virgin : Option VirginFiling := none
  visitor : Option International.VisitorVI := none
  reduce : Option International.ReductionVI := none
  deriving Repr, FromJson, ToJson

structure NonresidentAllowances where
  usAndForeignConnected : Nat
  imputed : Bool
  credit : Option Nat
  benefit : Option (Nat × Nat)
  jointSplit : Option (Int × Int)
  officialUS : Option Nat
  officialCA : Option Nat
  territory : Option PossessionBalance
  division : Option DivisionReturn
  reducible : Option Nat
  californiaAndVisitor : Option RealEstateLaw.IslandDecision
  deriving Repr, DecidableEq, ToJson

def alienAndIslands (x : AlienPersonalFlows) : NonresidentAllowances :=
  let b := x.benefits
  let credit := x.basket.bind fun c =>
    if c.exceptForStatusForcedOnUSSource > c.eligibleECITaxesIncludingThatPortion then none else
      some (if c.individualNRAOrForeignCorporationEngagedHere && b.fullAccurateReturnQualifies &&
          (x.nra || x.foreignFirm) then RealEstateLaw.followingECI c else 0)
  let benefit := if !x.nra || !RealEstateLaw.properClaim b.fuel ||
        (x.basket.isSome && credit.isNone && b.fullAccurateReturnQualifies) then none else
    some (RealEstateLaw.ordinary874 { b with permissible906 := credit.getD b.permissible906 })
  { usAndForeignConnected := (x.amounts.map International.beforeTreaty).sum
    imputed := (x.nra || x.foreignFirm) && (x.memberOfActiveUSPartnership || x.activeEstateOrTrustBeneficiary)
    credit := credit
    benefit := benefit
    jointSplit := x.community.map ReceiptsLaw.splitItem
    officialUS := x.diplomat.bind (ProtectedLaw.foreignPay false)
    officialCA := x.diplomat.bind (ProtectedLaw.foreignPay true)
    territory := x.island.bind islandResidence
    division := x.virgin.bind liveAndWorkVI
    reducible := x.reduce.bind (fun a => if a.foreignCorp && !(a.usVote.valid && a.usValue.valid) then none else some (International.scope934 a))
    californiaAndVisitor := x.visitor.bind (fun a => resolve (RealEstateLaw.islandOutcomes "US:932") (.visitorVI a)) }

def applyAlienAndIslands (x : AlienPersonalFlows) := some (alienAndIslands x)

def allowedAlien : AlienPersonalFlows :=
  { nra := true, foreignFirm := false, amounts := [⟨20000,0,.none⟩,⟨9000,0,.internationalTraffic true⟩],
    benefits := ⟨true,2400,100,800,500,270,3800,⟨31,180,61,74,20⟩,33,47,120⟩,
    basket := some ⟨true,40,390,320,260⟩, memberOfActiveUSPartnership := true,
    community := some { ReceiptsLaw.wages66 false with atLeastOneNRA := true },
    diplomat := some ⟨true,false,true,false,false,false,false,false,20000⟩ }

def islandsAllowance (place : International.Possession) : AlienPersonalFlows :=
  let p := (International.acrossOcean 179).days
  { allowedAlien with
    island := some ⟨p,place,.arrivedAfterUSFiling,80000,16000,7000,121000,140,300,0,0,true,false,false,false⟩ }

def wagesVirgin : AlienPersonalFlows :=
  { allowedAlien with
    virgin := some ⟨⟨90000,false,true⟩,some ⟨30000,true,false⟩,⟨24000,0,120000,30000,5100⟩,120000,true,true,true⟩,
    reduce := some ⟨false,1500,8700,true,⟨9,100⟩,⟨10,100⟩⟩ }

def californiaVisitor : AlienPersonalFlows :=
  { wagesVirgin with visitor := some (International.workingVI 3000 (some 2800)) }

theorem puerto_exclusion_depends_on_source :
    ((alienAndIslands (islandsAllowance .puertoRico)).territory.map PossessionBalance.excluded) = some 80000 ∧
    ((alienAndIslands (islandsAllowance .samoa)).territory.map PossessionBalance.excluded) = some 96000 :=
  by decide +kernel

theorem limit906_and_protected_withholding :
    let x := allowedAlien
    (alienAndIslands x).credit = some 260 ∧
    (alienAndIslands { x with benefits := { x.benefits with fullAccurateReturnQualifies := false } }).benefit =
       some (0,RealEstateLaw.survives874 x.benefits) := by decide +kernel

theorem joint_virgin_higher_agi :
    (((alienAndIslands wagesVirgin).division.bind DivisionReturn.toIslands).map
      International.DistributionVI.stillDueVI) = some 900 := by decide +kernel

def alienGrossBeforeTreatiesRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let val (b : Bool) (n : Nat) := valueIf b n
  let taxable := x.amounts.filter (fun a => !International.excluded872 a.excluded)
  let exempt (k : Nat) := val x.nra (((x.amounts.filter (fun a => receiptExemption a.excluded == k)).map (fun a => a.usSource + a.foreignConnectedOnly)).sum)

  List.flatten
    [[[val x.nra v.usAndForeignConnected],
      [val x.nra ((taxable.map International.AlienAmount.usSource).sum)],
      [val x.nra ((taxable.map International.AlienAmount.foreignConnectedOnly).sum)],
      [countIf x.nra (x.amounts.length-taxable.length)],
      [exempt 1],
      [exempt 1]],
     List.replicate 3 [exempt 2],
     [[exempt 3],
      [exempt 4]],
     List.replicate 3 [exempt 1]]

def alienCostRecoveryRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let b := x.benefits
  let filed := x.nra && b.fullAccurateReturnQualifies

  [[cashProjection v.benefit (fun z => z.1)],
   [ok filed],
   [val filed b.additionalAllowedUSCasualtyTheft],
   [val filed b.additionalAllowedCharity],
   [val filed 0],
   [cashProjection x.basket (fun z => z.exceptForStatusForcedOnUSSource)]]

def alienQualifyingReturnRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[cashProjection v.benefit (fun z => z.2)],
   [val x.nra 0],
   [cashProjection v.credit (fun z => z)]]

def businessThroughEntityRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies := x.nra || x.foreignFirm

  [[ok v.imputed],
   [ok (applies && x.memberOfActiveUSPartnership)],
   [ok (applies && x.activeEstateOrTrustBeneficiary)]]

def alienOnIslandRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (v.territory.any (fun z => z.alienUnderOne))],
   [num (v.territory.map (fun z => z.reference))],
   [cashProjection v.territory (fun z => z.excluded)],
   [cashProjection v.territory (fun z => z.excluded)]]

def communityNonresidentRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let spouse (k : Nat) := cashProjection (v.jointSplit.filter (fun _ => x.community.any (fun t => communitySource t.kind == k))) Prod.fst

  List.flatten
    [[[ok (x.community.any (fun z => OrdinaryBase.regulates (ReceiptsLaw.circumstances z)))],
      [spouse 1],
      [spouse 2],
      [spouse 3],
      [spouse 4],
      [ok (x.community.any (fun z => z.election6013))]],
     List.replicate 3 [ok (x.community.any (fun z => z.communityUnderLaw && z.localLaw != .none))],
     [[ok (x.community.any (fun z => z.married7703a))]]]

def internationalPublicServiceRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.officialUS (fun z => z)],
   [ok (x.diplomat.any (fun z => !z.usCitizen || z.philippinesCitizen))],
   [ok (x.diplomat.any (fun z => z.foreignGovernment && z.comparableAndReciprocal))],
   [ok (x.diplomat.any (fun z => z.foreignGovernment && z.comparableAndReciprocal))],
   [traceIf x.diplomat.isSome "State certifies foreign country and nature of services to Treasury"],
   [ok (x.diplomat.isSome && v.officialUS.isNone)],
   [ok (x.diplomat.any (fun z => z.controlledCommercialEntity))],
   [ok (x.diplomat.any (fun z => z.foreignGovernment && z.primarilyCommercialActivity))]]

def alienCreditBasketRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies := x.nra || x.foreignFirm

  [[cashProjection v.credit (fun z => z)],
   [cashProjection x.basket (fun z => z.exceptForStatusForcedOnUSSource)],
   [ok x.nra],
   [ok x.foreignFirm],
   [cashProjection x.basket (fun z => z.capUnder904OnlyECI)],
   [traceIf applies "Exclude nonconnected tax under 871(a) and 881"],
   [traceIf true "Former paragraphs (4) and (5) repealed"],
   [traceIf x.foreignFirm "Exclude branch profits tax"]]

def pacificIncomeRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let val (b : Bool) (n : Nat) := valueIf b n
  let samoa := x.island.any (fun a => a.place == .samoa)
  let resident := v.territory.any PossessionBalance.resident
  let excluded := (v.territory.map PossessionBalance.excluded).getD 0

  [[val samoa excluded],
   [cashProjection (x.island.filter (fun _ => samoa && resident)) (fun a => a.eligibleTerritoryOnly)],
   [cashProjection (x.island.filter (fun _ => samoa && resident)) (fun a => a.connectedOnly)],
   [cashProjection v.territory (fun z => z.deniedExpenses)],
   [cashProjection v.territory (fun z => z.deniedExpenses)],
   [cashProjection v.territory (fun z => z.deniedCredit)],
   [cashProjection v.territory (fun z => z.deniedExpenses)],
   [val samoa excluded],
   [cashProjection x.island (fun z => z.salaryUSGovernment)]]

def islandSplitRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"
  let who := x.virgin.bind leadSpouseVI
  let joint := x.virgin.any (fun a => a.spouse.isSome)
  let living := who.any IslandResidentForVI.fullYearResident
  let paid := v.division.bind DivisionReturn.toIslands
  let visiting := paid.isSome

  List.flatten
    [[[ok visiting],
      [ok visiting],
      [ok (who.any IslandResidentForVI.citizenOrUSResidentOther)],
      [ok (x.virgin.any (fun z => z.viSourceOrConnectedIncome))],
      [ok (joint && visiting)],
      [ok visiting],
      [ok visiting],
      [cashProjection paid (fun a => a.viTax36)],
      [fractionProjection (x.virgin.filter (fun _ => visiting)) (fun a => ((a.division.viAGI : Int),a.division.worldwideAGI))],
      [cashProjection x.virgin (fun z => z.division.viAGI)],
      [cashProjection paid (fun a => a.credited)],
      [ok living],
      [ok living],
      [ok (joint && living)]],
     List.replicate 4 [ok living],
     [[ok (x.virgin.any (fun z => z.identifiesSources))],
      [ok (x.virgin.any (fun z => z.paidInFull))],
      [cashProjection v.division (fun z => z.excluded)],
      [cashProjection who IslandResidentForVI.agiIgnoringCommunity],
      [traceIf (visiting || living) "Apply section 937 source rules"]]]

def puertoRicoExclusionRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let val (b : Bool) (n : Nat) := valueIf b n
  let puerto := x.island.any (fun a => a.place == .puertoRico)
  let resident := v.territory.any PossessionBalance.resident
  let excluded := (v.territory.map PossessionBalance.excluded).getD 0

  [[val (puerto && resident) excluded],
   [val (puerto && resident) excluded],
   [val (puerto && !resident) excluded]]

def territoryLocalReliefRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.reducible (fun z => z)],
   [cashProjection v.reducible (fun z => z)],
   [ok (x.reduce.any (fun z => z.allocated932b))],
   [cashProjection x.reduce (fun z => z.additionalForeignNonConnectedTax)],
   [ok (x.reduce.any (fun z => z.foreignCorp))],
   [ok (x.reduce.any (fun z => z.usVote.valid && 10*z.usVote.owned < z.usVote.total))],
   [ok (x.reduce.any (fun z => z.usValue.valid && 10*z.usValue.owned < z.usValue.total))],
   [traceIf x.reduce.isSome "Apply section 937 source rules"]]

def residencyOfIslandsRows (x : AlienPersonalFlows) : TradeRows :=
  let v := alienAndIslands x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.territory.any (fun z => z.resident))],
   [ok (x.island.any (fun z => (International.alternatives z.days).any id))],
   [ok (x.island.any (fun z => z.days.noCloserConnectionElsewhere && z.days.noTaxHomeOutside))],
   [ok (x.island.any (fun z => z.days.noCloserConnectionElsewhere && z.days.noTaxHomeOutside))],
   [cashProjection x.island (fun z => z.eligibleTerritoryOnly)],
   [cashProjection x.island (fun z => z.eligibleTerritoryOnly)],
   [cashProjection v.territory (fun z => z.remains)],
   [ok (v.territory.any (fun z => z.form8898))],
   [ok (x.island.any (fun z => z.priorTransitionNoticeRequired))]]

def territoryIncomeCalcRule (k : String) (x : AlienPersonalFlows) : Option (Resolution NonresidentAllowances) := do
  guard (["US:872","US:873","US:874","US:875","US:876","US:879","US:893","US:906","US:931","US:932","US:933","US:934","US:937"].contains k)
  let r ← applyAlienAndIslands x
  return .onlyWhen true r r

theorem territoryIncomeCalc_exact (k : String) (x : AlienPersonalFlows) (r : NonresidentAllowances) :
    resolve (territoryIncomeCalcRule k) x = some r ↔ permits (territoryIncomeCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TerritoryIncomeQuestion where
  | alienGrossBeforeTreaties (facts : AlienPersonalFlows)
  | alienCostRecovery (facts : AlienPersonalFlows)
  | alienQualifyingReturn (facts : AlienPersonalFlows)
  | businessThroughEntity (facts : AlienPersonalFlows)
  | alienOnIsland (facts : AlienPersonalFlows)
  | communityNonresident (facts : AlienPersonalFlows)
  | internationalPublicService (facts : AlienPersonalFlows)
  | alienCreditBasket (facts : AlienPersonalFlows)
  | pacificIncome (facts : AlienPersonalFlows)
  | islandSplit (facts : AlienPersonalFlows)
  | puertoRicoExclusion (facts : AlienPersonalFlows)
  | territoryLocalRelief (facts : AlienPersonalFlows)
  | residencyOfIslands (facts : AlienPersonalFlows)
  deriving Repr, ToJson, FromJson

def territoryIncomePlan : TerritoryIncomeQuestion → Plan TradeEffect
  | .alienGrossBeforeTreaties x => ⟨"US:872",alienGrossBeforeTreatiesRows x⟩
  | .alienCostRecovery x => ⟨"US:873",alienCostRecoveryRows x⟩
  | .alienQualifyingReturn x => ⟨"US:874",alienQualifyingReturnRows x⟩
  | .businessThroughEntity x => ⟨"US:875",businessThroughEntityRows x⟩
  | .alienOnIsland x => ⟨"US:876",alienOnIslandRows x⟩
  | .communityNonresident x => ⟨"US:879",communityNonresidentRows x⟩
  | .internationalPublicService x => ⟨"US:893",internationalPublicServiceRows x⟩
  | .alienCreditBasket x => ⟨"US:906",alienCreditBasketRows x⟩
  | .pacificIncome x => ⟨"US:931",pacificIncomeRows x⟩
  | .islandSplit x => ⟨"US:932",islandSplitRows x⟩
  | .puertoRicoExclusion x => ⟨"US:933",puertoRicoExclusionRows x⟩
  | .territoryLocalRelief x => ⟨"US:934",territoryLocalReliefRows x⟩
  | .residencyOfIslands x => ⟨"US:937",residencyOfIslandsRows x⟩

abbrev territoryIncomeRule := readPlan territoryIncomePlan
theorem territoryIncome_cases (k : String) (x : TerritoryIncomeQuestion) (v : Judgments TradeEffect) :
    resolve (territoryIncomeRule k) x = some v ↔ permits (territoryIncomeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
