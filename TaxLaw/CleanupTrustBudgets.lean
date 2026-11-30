import TaxLaw.MarketEntries
import TaxLaw.RoadAccountAllocations

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive OilPurpose where
  | removal | costs | resourceDamage | highSeas | revolving | pollutionAct | deepwater | offshore | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SuperPurpose where
  | cerclaA | cerclaC | cerclaM | subsequentSpecific | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CleanupTrust where
  barrelLevy : AgencyFunds.DepositCheck
  asOf : California.Date
  resourcesPrior : Nat
  requestedClaim : Nat
  authorizedAdvance : Nat
  outstandingAdvances : Nat
  treasuryInterest : Nat
  investmentIncome : Nat
  availableForRepayment : Bool
  determinationsPaidInOrder : Bool
  allowableAppropriation : Bool
  deriving Repr, ToJson, FromJson

structure SuperClaim where
  fund : CleanupTrust
  purpose : SuperPurpose
  authorized1986 : Nat
  tax4661and4671 : Nat
  recoveries : Nat
  cleanWater : Nat
  penalties : Nat
  punitive : Nat
  expected24Months : Nat
  cooperation : Bool
  violation1985 : Bool
  fromMcColl : Bool
  permitIssued : Option California.Date
  deriving Repr, ToJson, FromJson

structure TankClaim where
  fund : CleanupTrust
  s4041d : Nat
  s4081rate : Nat
  s4042rate : Nat
  dieselBoatTax : Nat
  s9003Recovery : Nat
  authorizedWasteProject : Bool
  stopTank : Bool
  extension2026 : Bool
  liquidatedDate : Option California.Date
  highway : RoadGrant
  deriving Repr, ToJson, FromJson

structure OilClaim where
  fund : CleanupTrust
  purpose : OilPurpose
  naturalRecovery : Nat
  subrogation : Nat
  revolvingTransfer : Nat
  deepwaterTransfer : Nat
  offshoreTransfer : Nat
  alaskaTransfer : Nat
  penalties : Nat
  priorIncident : Nat
  priorResource : Nat
  deriving Repr, ToJson, FromJson

-- All monetary amounts below are cents.
structure CleanupFunding where
  receipts : Nat
  grantTransfer : Nat
  advance : Nat
  dueOnAdvance : Nat
  roomForClaim : Nat
  paidInFull : Option Nat
  deriving Repr, DecidableEq, ToJson
def cleanupBudget (q : CleanupTrust) (incoming outgoing advanceLimit deadline limit reserve : Nat)
    (qualified : Bool) : CleanupFunding :=
  let borrow := if q.asOf.stamp ≤ deadline then min q.authorizedAdvance (advanceLimit-q.outstandingAdvances) else 0
  let repay := if deadline > 0 && (q.asOf.stamp ≥ deadline || q.availableForRepayment)
    then q.outstandingAdvances+q.treasuryInterest else 0
  let room := min limit (q.resourcesPrior+incoming+borrow-outgoing-repay-reserve)
  let payable := qualified && q.allowableAppropriation && q.determinationsPaidInOrder &&
    q.requestedClaim ≤ room
  ⟨incoming,outgoing,borrow,repay,room,if payable then some q.requestedClaim else none⟩

def permitWindow (x : SuperClaim) := x.permitIssued.any (fun d => 19830101 < d.stamp && d.stamp < 19841101)
def excludedSite (x : SuperClaim) := x.cooperation && x.violation1985 && permitWindow x && x.fromMcColl

def contamination (x : SuperClaim) : Option CleanupFunding := do
  let petroleum ← (AgencyFunds.checkDeposit x.fund.barrelLevy).toOption
  let receipts := petroleum.superfundCents+x.fund.investmentIncome+x.authorized1986+x.tax4661and4671+
    x.recoveries+x.cleanWater+x.penalties+x.punitive
  return cleanupBudget x.fund receipts 0 x.expected24Months 20321231
    (x.fund.resourcesPrior+receipts+x.expected24Months) 0 (x.purpose != .other && !excludedSite x)

def tankStopped (x : TankClaim) :=
  x.stopTank && !x.liquidatedDate.any (·.stamp < transportationCutoff x.extension2026)
def tankActivity (x : TankClaim) : CleanupFunding :=
  let transfer := if [.tank3,.tank6,.fast2015,.fast2016,.fast2017].contains x.highway then
    100*(roadCapital x.highway).1 else 0
  let receipts := x.fund.investmentIncome + if tankStopped x then 0 else
    (x.s4041d+x.s4081rate-x.dieselBoatTax)+x.s4042rate+x.s9003Recovery
  cleanupBudget x.fund receipts transfer 0 0 (x.fund.resourcesPrior+receipts) 0 x.authorizedWasteProject

def spillActivity (x : OilClaim) : Option CleanupFunding := do
  let petroleum ← (AgencyFunds.checkDeposit x.fund.barrelLevy).toOption
  let receipts := petroleum.spillCents+x.fund.investmentIncome+x.naturalRecovery+x.subrogation+
    x.revolvingTransfer+x.deepwaterTransfer+x.offshoreTransfer+x.alaskaTransfer+x.penalties
  let headroom := 150000000000-x.priorIncident
  let limit := if x.purpose == .resourceDamage then min headroom (75000000000-x.priorResource) else headroom
  let reserve := if x.purpose == .removal then 0 else 3000000000
  return cleanupBudget x.fund receipts 0 100000000000 19941231 limit reserve (x.purpose != .other)

def fundOilCase : CleanupTrust :=
  ⟨AgencyFunds.barrels 0 false,⟨2025,1,1⟩,3000000000,9001,0,0,0,0,false,true,true⟩
def naturalSpill : OilClaim :=
  ⟨fundOilCase,.resourceDamage,0,0,0,0,0,0,0,0,0⟩
theorem oil_floor_removal_exception :
    ((spillActivity naturalSpill).bind (·.paidInFull)) = none ∧
    ((spillActivity {naturalSpill with purpose := .removal}).bind (·.paidInFull)) = some 9001 := by
  decide +kernel

inductive CleanupAccount where
  | assessed (v : Option CleanupFunding)
  deriving Repr, DecidableEq, ToJson

def superDisbursementValue (x : SuperClaim) : CleanupAccount :=
  .assessed (contamination x)

def leakingTankBudgetValue (x : TankClaim) : CleanupAccount :=
  .assessed (some (tankActivity x))

def oilDisbursementValue (x : OilClaim) : CleanupAccount :=
  .assessed (spillActivity x)


def superDisbursementRows (x : SuperClaim) : TradeRows :=
  let v := superDisbursementValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let p := x.fund
  let d := match v with | .assessed o => o
  let credited := (AgencyFunds.checkDeposit p.barrelLevy).toOption
  let grab (f : CleanupFunding → Nat) := pay d.isSome ((d.map f).getD 0)
  let c := d.bind (·.paidInFull)
  let due (b : Bool) := pay (b && c.isSome) (c.getD 0)

  List.flatten
    [[[grab (·.receipts)],
      [grab (·.receipts)],
      [pay true x.authorized1986],
      [pay true p.investmentIncome],
      [grab (·.receipts)],
      [pay true x.tax4661and4671],
      [pay true x.recoveries],
      [pay true x.cleanWater],
      [pay true x.penalties],
      [pay true x.punitive],
      [pay credited.isSome ((credited.map (·.superfundCents)).getD 0)],
      [due true],
      [due true],
      [due (x.purpose == .cerclaA)],
      [due (x.purpose == .cerclaC)],
      [due (x.purpose == .cerclaM)],
      [due (x.purpose == .subsequentSpecific)],
      [pay (excludedSite x) 0],
      [ok (x.cooperation && x.violation1985)],
      [ok (x.cooperation && permitWindow x)],
      [ok (x.cooperation && x.fromMcColl)],
      [grab (·.advance)],
      [pay true x.expected24Months],
      [grab (·.dueOnAdvance)],
      [dateIf true ⟨2032,12,31⟩],
      [pay true p.treasuryInterest]],
     List.replicate 3 [due p.determinationsPaidInOrder]]

def leakingTankBudgetRows (x : TankClaim) : TradeRows :=
  let v := leakingTankBudgetValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let p := x.fund
  let d := match v with | .assessed o => o
  let grab (f : CleanupFunding → Nat) := pay d.isSome ((d.map f).getD 0)
  let c := d.bind (·.paidInFull)
  let due (b : Bool) := pay (b && c.isSome) (c.getD 0)
  let t := (tankActivity x).grantTransfer

  List.flatten
    [[[grab (·.receipts)],
      [grab (·.receipts)],
      [pay (!tankStopped x) x.s4041d],
      [pay (!tankStopped x) x.s4081rate],
      [pay (!tankStopped x) x.s4042rate],
      [pay (!tankStopped x) x.s9003Recovery],
      [pay true x.dieselBoatTax],
      [due x.authorizedWasteProject],
      [pay (x.highway == .tank3) t],
      [pay (x.highway == .tank6) t],
      [pay ([.fast2015,.fast2016,.fast2017].contains x.highway) t],
      [pay (x.highway == .fast2015) t],
      [pay (x.highway == .fast2016) t],
      [pay (x.highway == .fast2017) t],
      [pay ([.fast2015,.fast2016,.fast2017].contains x.highway) t]],
     List.replicate 3 [due p.determinationsPaidInOrder],
     List.replicate 3 [pay (tankStopped x) 0],
     [[ok (x.stopTank && !tankStopped x)]]]

def oilDisbursementRows (x : OilClaim) : TradeRows :=
  let v := oilDisbursementValue x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let p := x.fund
  let d := match v with | .assessed o => o
  let credited := (AgencyFunds.checkDeposit p.barrelLevy).toOption
  let grab (f : CleanupFunding → Nat) := pay d.isSome ((d.map f).getD 0)
  let c := d.bind (·.paidInFull)
  let due (b : Bool) := pay (b && c.isSome) (c.getD 0)

  List.flatten
    [[[grab (·.receipts)],
      [grab (·.receipts)],
      [pay credited.isSome ((credited.map (·.spillCents)).getD 0)],
      [pay true x.naturalRecovery],
      [pay true x.subrogation],
      [pay true x.revolvingTransfer],
      [pay true x.deepwaterTransfer],
      [pay true x.offshoreTransfer],
      [pay true x.alaskaTransfer],
      [pay true x.penalties],
      [due true],
      [due ([.removal,.costs,.resourceDamage].contains x.purpose)],
      [due (x.purpose == .highSeas)],
      [due (x.purpose == .revolving)],
      [due (x.purpose == .pollutionAct)],
      [due (x.purpose == .deepwater)],
      [due (x.purpose == .offshore)],
      [grab (·.roomForClaim)],
      [pay true (150000000000-x.priorIncident)],
      [pay (x.purpose == .resourceDamage) (75000000000-x.priorResource)],
      [grab (·.roomForClaim)],
      [grab (·.advance)],
      [grab (·.advance)],
      [grab (·.dueOnAdvance)],
      [dateIf true ⟨1994,12,31⟩]],
     List.replicate 3 [pay true p.treasuryInterest],
     List.replicate 3 [due p.determinationsPaidInOrder],
     [[checkIf true "Dated Oil Pollution Act references"]]]

inductive CleanupTrustsQuestion where
  | superDisbursement (facts : SuperClaim)
  | leakingTankBudget (facts : TankClaim)
  | oilDisbursement (facts : OilClaim)
  deriving Repr, ToJson, FromJson

def cleanupTrustsPlan : CleanupTrustsQuestion → Plan TradeEffect
  | .superDisbursement x => ⟨"US:9507",superDisbursementRows x⟩
  | .leakingTankBudget x => ⟨"US:9508",leakingTankBudgetRows x⟩
  | .oilDisbursement x => ⟨"US:9509",oilDisbursementRows x⟩

abbrev cleanupTrustsRule := readPlan cleanupTrustsPlan
theorem cleanupTrusts_cases (k : String) (x : CleanupTrustsQuestion) (v : Judgments TradeEffect) :
    resolve (cleanupTrustsRule k) x = some v ↔ permits (cleanupTrustsRule k) x v :=
  prescribed_effect _ _ _

def cleanupTrustsAnswer (x : CleanupTrustsQuestion) :=
  some (match x with
    | .superDisbursement q => superDisbursementValue q
    | .leakingTankBudget q => leakingTankBudgetValue q
    | .oilDisbursement q => oilDisbursementValue q)

def cleanupTrustsCalcRule (k : String) (x : CleanupTrustsQuestion) : Option (Resolution CleanupAccount) := do
  let ok : Bool := match x with
    | .superDisbursement _ => k == "US:9507"
    | .leakingTankBudget _ => k == "US:9508"
    | .oilDisbursement _ => k == "US:9509"
  guard ok
  let r ← cleanupTrustsAnswer x
  return .onlyWhen true r r

theorem cleanupTrustsCalc_exact (k : String) (x : CleanupTrustsQuestion) (r : CleanupAccount) :
    resolve (cleanupTrustsCalcRule k) x = some r ↔ permits (cleanupTrustsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
