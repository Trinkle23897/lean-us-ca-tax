import TaxLaw.ExemptionComponents
import TaxLaw.ClergyService
import TaxLaw.TwoPayrollBases

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TaxCode.Individual (Filing)
namespace EarningsFormat
deriving instance Repr, ToJson, FromJson for SE.Item, SE.Occupation, SE.Objection, SE.Method, SE.Coverage
end EarningsFormat

structure ReceiptSE where
  source : SE.Item
  service : SE.Occupation
  netAmount : Int
  agricultural : Bool
  deriving Repr, ToJson, FromJson

structure EarningsYear where
  year : Nat
  filing : Filing
  scope : SE.Coverage
  receipts : List ReceiptSE
  selected : Nat
  election : SE.Method
  socialWages : Nat
  medicareWages : Nat
  spouseNetMedical30kAlreadyTaxed : Nat := 0
  exemptForeignSocial30k : Nat := 0
  exemptForeignMedical30k : Nat := 0
  ministry : Option SE.Ministry := none
  sect : Option SE.Objection := none
  ministerIsPractitioner : Bool := false
  community : Bool := false
  qualifiedVenture : Bool := false
  partner : Bool := false
  cashMethod : Bool := false
  provision3121b : Nat := 0
  goodsNotInventory : Bool := false
  timber : Bool := false
  optionsDealer : Bool := false
  deceasedOrdinaryShareWithSuccessors : Option Int := none
  monthsThroughDeath : Nat := 0
  partnershipMonths : Nat := 12
  deriving Repr, ToJson, FromJson

namespace EarningsYear
def permittedYear (x : EarningsYear) := x.year==2025 || x.year==2026
def lower (x : EarningsYear) := if x.year==2026 then 7560 else 7240
def upper (x : EarningsYear) := 3*x.lower/2
def oasdi (x : EarningsYear) := if x.year==2026 then 184500 else 176100
def exempt (x : EarningsYear) := x.scope.effectiveSectExemption || x.sect.any (fun s=>SE.sectExempt s x.year)
def validMinistry (x : EarningsYear) := (x.ministry.bind SE.irrevocableFrom).any (·≤x.year)
def service (x : EarningsYear) (t : SE.Occupation) := match t with
  | .ministerOrderPractitioner vow e => SE.serves (.ministerOrderPractitioner vow (e || x.validMinistry))
  | _ => SE.serves t
def subtotal (x : EarningsYear) (farm : Bool) :=
  ((x.receipts.filter (fun r=>r.agricultural==farm && x.service r.service && SE.count r.source)).map (·.netAmount)).sum

-- Include in receipts a deceased partner's actual share allocated through
-- death. This separate monthly computation uses a ratable full-month year.
def deceasedPortion (x : EarningsYear) := x.deceasedOrdinaryShareWithSuccessors.bind fun g =>
  if x.monthsThroughDeath==0 || x.partnershipMonths<x.monthsThroughDeath then none
  else some ((g:Rat)*x.monthsThroughDeath/x.partnershipMonths)

def inputs (x : EarningsYear) : SE.Method :=
  {x.election with farmNet:=x.subtotal true, nonfarmNet:=x.subtotal false}

def methodOK (x : EarningsYear) :=
  let m := x.inputs
  if x.year==2025 then SE.permitted m else x.year==2026 &&
    (!m.farm || m.farmGross≤x.upper || m.farmNet<8186) &&
    (!m.nonfarm || (m.nonfarmNet<8186 && 100000*m.nonfarmNet<72189*m.nonfarmGross &&
      2≤m.previousThreeMeeting400 && m.previousThreeMeeting400≤3 && m.previousNonfarmUses<5))
def choice30k (x : EarningsYear) :=
  let m := x.inputs
  min (x.lower*30000) (20000*((if m.farm then m.farmGross else 0)+(if m.nonfarm then m.nonfarmGross else 0)))
def ordinary (x : EarningsYear) :=
  SE.ordinary30k x.inputs-(SE.optional30k x.inputs:Int)+x.choice30k
def medical30k (x : EarningsYear) :=
  SE.floor30k 400 x.ordinary + SE.floor30k 100 (27705*x.election.churchWages)

def result (x : EarningsYear) : Option SE.Income := do
  guard (x.permittedYear && (x.filing== Filing.mfj || x.spouseNetMedical30kAlreadyTaxed==0))
  let subject := SE.covered x.scope && !x.exempt
  guard (!subject || x.methodOK)
  let med := if subject then x.medical30k else 0
  let social := min med (30000*(x.oasdi-x.socialWages))
  guard (x.exemptForeignSocial30k≤social && x.exemptForeignMedical30k≤med &&
    social-x.exemptForeignSocial30k≤med-x.exemptForeignMedical30k)
  return ⟨x.filing,social,med,x.exemptForeignSocial30k,x.exemptForeignMedical30k,x.medicareWages⟩

def threshold (x : EarningsYear) := (TaxCode.Individual.A.amtThreshold x.filing).toNat
def availableThreshold (x : EarningsYear) :=
  30000*(x.threshold-x.medicareWages)-x.spouseNetMedical30kAlreadyTaxed
def taxParts (x : EarningsYear) : Option (Nat × Nat × Nat) := do
  let r ← x.result
  let n := r.medicare30k-r.totalizedMedical30k
  return (124*(r.ss30k-r.totalizedSocial30k),29*n,9*(n-x.availableThreshold))
def taxRows (x : EarningsYear) :=
  let n := x.taxParts
  let (ss,med,extra) := n.getD (0,0,0)
  let tax := fun v=>fractionLine n.isSome v 30000000
  let limit := fun k=>baseLine (n.isSome && k) x.threshold
  [tax ss ++ missingEstimate n.isNone "Verify 2025 or 2026, optional methods and totalization limits.",
   tax med,tax extra,limit (x.filing== Filing.mfj),limit (x.filing== Filing.mfs),limit (x.filing != Filing.mfj && x.filing != Filing.mfs),
   fractionLine n.isSome x.availableThreshold 30000,
   fractionLine n.isSome x.exemptForeignSocial30k 30000 ++ fractionLine n.isSome x.exemptForeignMedical30k 30000]

def receiptRows (x : EarningsYear) : List EstimateLine :=
  let entry := x.receipts[x.selected]?
  let r := entry.getD ⟨.operation,.employee,0,false⟩
  let count := x.service r.service && SE.count r.source
  let i := match r.source with
    | .rent .. => 1 | .registeredInterestOrDividend .. => 2 | .capitalOrTimber .. => 4
    | .otherDisposition .. => 6 | .section172or151or199deduction => 9
    | .nondistributedPartnershipShareClosingInYear => 12 | .puertoRico933or931or911Income => 13
    | .minister107or119or911 .. => 15 | .partnerRetirement .. => 17 | .limitedPartner .. => 25
    | .churchEmployee => 26 | .tribalFishing .. => 27 | _ => 0
  let (noWork,noDebt,noCapital) := match r.source with
    | .partnerRetirement _ a b c => (a,b,c) | _ => (false,false,false)
  let n := x.inputs
  let a := x.result
  let t := metTest
  let mark := fun tag => signedLine (i==tag && entry.isSome) (if count then r.netAmount else 0)
  let profit := n.nonfarmNet+n.farmNet
  let optionalFarm := x.methodOK && n.farm
  let low := n.farmGross≤x.upper
  let optional := fun b => fractionLine (b && optionalFarm) (min (20000*n.farmGross) (30000*x.lower)) 30000
  [signedLine x.permittedYear profit,mark 1,mark 2,t (i==4 || i==6),t (i==4 && !x.timber),
   t (i==4 && x.timber),mark 6,t (i==6 && count && !x.goodsNotInventory),t (i==6 && count && x.goodsNotInventory),
   mark 9,t x.community,taxLine (x.community && !x.partner) "Attribute to operating spouse(s).",
   taxLine (x.community && x.partner) "Assign the full partnership share to the partner.",mark 13,mark 9,mark 15,
   mark 13,mark 17,t noWork,t noDebt,t noCapital,mark 13,
   fractionLine (x.permittedYear && !n.farm && !n.nonfarm) (765*profit.toNat) 10000,signedLine x.permittedYear profit,
   rateAtRow x.permittedYear 765 10000,mark 25,mark 26,mark 27,mark 9,t x.qualifiedVenture,t (i==12),
   optional (low && !x.partner),optional (!low && !x.partner),optional (low && x.partner),optional (!low && x.partner),
   baseLine optionalFarm n.farmGross,t x.cashMethod,t (!x.cashMethod),taxLine optionalFarm "Aggregate the eligible farm operations.",
   fractionLine (n.nonfarm && a.isSome) x.choice30k 30000,
   fractionLine a.isSome ((a.map (·.medicare30k)).getD 0) 30000 ++ missingEstimate a.isNone "Review coverage and methods.",
   fractionLine a.isSome ((a.map (·.ss30k)).getD 0) 30000,t (x.ordinary<12000000),baseLine true x.socialWages]
end EarningsYear

end TaxLaw.IncomeDeductionsLaw
