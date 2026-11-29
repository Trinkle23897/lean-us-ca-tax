import TaxLaw.OneCreditForTwoTenants
import TaxLaw.ContributedCredit
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Allowed delivery grant)

/-- Current-year capacity already reflects the applicable credit priority and
    minimum tax. Use for one vintage, with separately established tolling. -/
structure Posting where
  used : Nat
  carried : Nat
  expired : Nat
  deriving DecidableEq,Repr,ToJson

def post (a : Allowed) (capacity age : Nat) : Posting :=
  match a.normalCarryYears with
  | none => ⟨min capacity a.earned, a.earned-capacity,0⟩
  | some last =>
    if age>last then ⟨0,0,a.earned⟩
    else if age=last then ⟨min capacity a.earned,0,a.earned-capacity⟩
    else ⟨min capacity a.earned,a.earned-capacity,0⟩

theorem conserved (a : Allowed) (capacity age : Nat) :
    let y := post a capacity age
    y.used+y.carried+y.expired=a.earned ∧ y.used≤capacity := by
  unfold post
  split <;> dsimp <;> grind

inductive ReceiptField where
  | authorizedSignature | date | declaration58501 | kind | amount | donor
  | recipientName | address | distance | transporter | value | origin
  deriving DecidableEq,Repr,ToJson,FromJson

def certificateItems (transport : Bool) : List ReceiptField :=
  [.authorizedSignature,.date,.declaration58501,.kind,.amount,.donor,.recipientName,.address]
    ++ if transport then [.distance,.transporter] else [.value,.origin]

structure Receipt where
  delivered : Bool
  recorded : List ReceiptField
  boardRequested : Bool
  deriving Repr,ToJson,FromJson

structure RequiredReceipt where
  donorProvidesOriginAndValue : Bool
  doneeMustIssue : Bool
  taxpayerMustCopy : Bool
  missing : List ReceiptField
  deriving DecidableEq,Repr,ToJson

def requireReceipt (freight qualifies : Bool) (x : Receipt) : RequiredReceipt :=
  let due := x.delivered && qualifies
  ⟨qualifies && !freight,due,due && x.boardRequested,
    if due then (certificateItems freight).filter fun f => !x.recorded.contains f else []⟩

theorem missing_on_delivery (freight qualifies : Bool) (x : Receipt) (f : ReceiptField) :
    f ∈ (requireReceipt freight qualifies x).missing ↔
     x.delivered ∧ qualifies ∧ f ∈ certificateItems freight ∧ f ∉ x.recorded := by
  by_cases h : x.delivered ∧ qualifies <;> simp [requireReceipt,h] <;> grind

structure Shipment where
  yearBeginning : Nat
  transported : Bool
  agriculturalGiftUnderCh5 : Bool
  totalCost : Nat
  ownPaidOrIncurred : Nat
  claims : Bool
  taxCapacity : Nat
  receipt : Receipt
  deriving Repr,ToJson,FromJson

structure Freight where
  beforeRoundingCents : Nat
  amount : Allowed
  current : Posting
  receipt : RequiredReceipt
  deriving DecidableEq,Repr,ToJson

def CarrierQualifies (x : Shipment) : Prop :=
  1996 ≤ x.yearBeginning ∧ x.transported ∧ x.agriculturalGiftUnderCh5
  deriving Decidable

def transport (x : Shipment) : Option Freight := do
  if x.ownPaidOrIncurred>x.totalCost then none
  else
    let q := decide (CarrierQualifies x)
    let n := if q then x.ownPaidOrIncurred else 0
    let a := delivery (if x.claims then n else 0)
    some ⟨50*n,a,post a x.taxCapacity 0,requireReceipt true q x.receipt⟩

theorem carrier_terms (x : Shipment) (v : Freight) :
    transport x=some v ↔ x.ownPaidOrIncurred≤x.totalCost ∧
     let n := if CarrierQualifies x ∧ x.claims then (x.ownPaidOrIncurred+1)/2 else 0
     v=⟨if CarrierQualifies x then 50*x.ownPaidOrIncurred else 0, grant n none n,
        ⟨min x.taxCapacity n,n-x.taxCapacity,0⟩,
        requireReceipt true (decide (CarrierQualifies x)) x.receipt⟩ := by
  by_cases b : CarrierQualifies x <;> cases c : x.claims <;>
    simp [transport,delivery,grant,post,b,c,eq_comm]

/-- Section 23608(b) uses each transporter's own cost. The exact amounts
    allocate the shared credit proportionally before individual return rounding. -/
theorem shared_costs (total p q : Nat) (h : p+q=total) :
    50*p+50*q=50*total ∧ (50*p)*total=(50*total)*p := by
  constructor
  · omega
  · ac_rfl

def shipment (claim : Bool) : Shipment :=
  ⟨2025,true,true,1200,441,claim,80,⟨true,certificateItems true,true⟩⟩
end TaxLaw.StateCreditLaw
