import TaxLaw.LayeredPump
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive Movement where
 | terminal (here rack : Bool)
 | refinery (here bulk refinerLicensed ownerLicensed rack : Bool)
 | entry (forCoveredPurpose bulk entererLicensed : Bool)
 | unregistered (here alreadyTaxable : Bool)
 | blendedByMaker (here : Bool) (previouslyTaxed : Nat)
 deriving Repr,ToJson,FromJson
inductive Payer where
 | holder | refiner | enterer | sellerOrRemover | blender
 deriving Repr,DecidableEq,ToJson
def quantity (n : Nat) : Movement → Payer × Nat
 | .terminal here rack => (.holder,if here && rack then n else 0)
 | .refinery here bulk licensed owner rack =>
   (.refiner,if here && (rack || (bulk && (!licensed || !owner))) then n else 0)
 | .entry purpose bulk licensed => (.enterer,if purpose && (!bulk || !licensed) then n else 0)
 | .unregistered here prior => (.sellerOrRemover,if here && !prior then n else 0)
 | .blendedByMaker here prior => (.blender,if here then n-prior else 0)
theorem new_blend_only (n k : Nat) :
 (quantity (n+k) (.blendedByMaker true n)).2 = k := by simp [quantity]
structure Backup where
 highwayTankDelivery : Bool
 sale : Bool
 dyedDiesel : Bool
 liquidOtherwiseUntaxed : Bool
 jetChapterOnly : Bool
 refundAllowed : Bool
def backup (diesel : Bool) (b : Backup) :=
 let tankOnly := b.liquidOtherwiseUntaxed || (diesel && (b.dyedDiesel || b.jetChapterOnly))
 (b.highwayTankDelivery && (tankOnly || b.refundAllowed), b.sale && b.refundAllowed,
  b.sale && b.highwayTankDelivery && tankOnly)
def anyBackup (diesel : Bool) (b : Backup) :=
 let (a,c,d) := backup diesel b
 a || c || d
structure Terminal where
 diesel : Bool
 taxedCAAtRack : Bool
 positionHeldByOtherUnlicensed : Bool
 operatorLicensed : Bool
 irsUnexpired : Bool
 reasonToDoubt : Bool
 misrepresentedAsMarked : Bool
 gallons : Nat
 removal : Date
 deriving Repr,ToJson,FromJson
def protectedAtRack (x : Terminal) := x.operatorLicensed && x.irsUnexpired && !x.reasonToDoubt
def together (x : Terminal) :=
 x.taxedCAAtRack && x.positionHeldByOtherUnlicensed && !protectedAtRack x
def falseDocs (x : Terminal) :=
 x.taxedCAAtRack && x.diesel && x.misrepresentedAsMarked
structure Parties where
 positionMills : Nat
 jointOperatorMills : Nat
 taxableOnceMills : Nat
 certificateProtection : Bool
 separateShippingLiability : Bool
 deriving Repr,DecidableEq,ToJson
def exposed (x : Terminal) (r : Nat) : Parties :=
 let m := if x.taxedCAAtRack then r*x.gallons else 0
 ⟨m, if together x || falseDocs x then m else 0, m,protectedAtRack x,falseDocs x⟩
theorem not_a_second_tax (x : Terminal) (r : Nat) :
 max (exposed x r).positionMills (exposed x r).jointOperatorMills = (exposed x r).taxableOnceMills := by
 simp only [exposed]; split <;> grind
theorem independent_document_ground (x : Terminal) (r : Nat) (h : falseDocs x) :
 (exposed x r).jointOperatorMills=(exposed x r).positionMills := by simp [exposed,h]
def atTerminal (x : Terminal) : Except String Parties := do
 let some r := rate x.diesel false x.removal | throw "Only 2025 ordinary gas or diesel at a California rack."
 return exposed x r
def shipment (falsePaper protectedCert : Bool) : Terminal :=
 ⟨true,true,true,true,protectedCert,false,falsePaper,10000,⟨2025,7,1⟩⟩
def paymentByOther (credited irsApproves primaryOther stateElects : Bool) :=
 if credited then "satisfied" else if irsApproves && primaryOther && stateElects then "other"
 else "refinerOrPositionHolder"
def missing (stockAbsent rebutted ordinaryCare entrustedConversion knowinglyReceived : Bool) :=
 let diverted := stockAbsent && ordinaryCare && entrustedConversion
 (stockAbsent && !rebutted && !diverted,diverted,diverted && knowinglyReceived)
def taxableBy (p : Payer) (n : Nat) (kind : Movement) :=
 let a := quantity n kind
 if a.1=p then a.2 else 0
def atRack_7362 : Article "CA:7362" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (n,here,rack) := q
    (quantity n (.terminal here rack)).2)⟩
def atRack_60051 : Article "CA:60051" :=
  ⟨atRack_7362.rule⟩
def additional_7363 : Article "CA:7363" :=
  ⟨onFacts (fun q : Nat × Movement =>
    let (n,kind) := q
    if (quantity n kind).1 = Payer.holder then 0 else (quantity n kind).2)⟩
def additional_60052 : Article "CA:60052" :=
  ⟨additional_7363.rule⟩
def also_7364 : Article "CA:7364" :=
  ⟨onFacts (backup false)⟩
def also_60058 : Article "CA:60058" :=
  ⟨onFacts (backup true)⟩
def whom_7365 : Article "CA:7365" :=
  ⟨onFacts (fun q : Nat × Movement =>
    let (n,kind) := q
    taxableBy .blender n kind)⟩
def whom_60055 : Article "CA:60055" :=
  ⟨whom_7365.rule⟩
def whom_7366 : Article "CA:7366" :=
  ⟨onFacts (fun q : Nat × Movement =>
    let (n,kind) := q
    taxableBy .enterer n kind)⟩
def whom_60061 : Article "CA:60061" :=
  ⟨whom_7366.rule⟩
def whom_7368 : Article "CA:7368" :=
  ⟨onFacts (fun q : Nat × Movement =>
    let (n,kind) := q
    taxableBy .holder n kind)⟩
def whom_60054 : Article "CA:60054" :=
  ⟨whom_7368.rule⟩
def whom_7369 : Article "CA:7369" :=
  ⟨onFacts (fun q : Nat × Movement =>
    let (n,kind) := q
    taxableBy .refiner n kind)⟩
def whom_60053 : Article "CA:60053" :=
  ⟨whom_7369.rule⟩
def fueler_7367 : Article "CA:7367" :=
  ⟨onFacts (fun q : Bool × Backup =>
    let (operatorFueler,b) := q
    operatorFueler && anyBackup false b)⟩
def fueler_60057 : Article "CA:60057" :=
  ⟨onFacts (fun q : Bool × Backup =>
    let (operatorFueler,b) := q
    operatorFueler && anyBackup true b)⟩
def qualified_60056 : Article "CA:60056" :=
  ⟨onFacts (fun q : Bool × Backup =>
    let (qualified,b) := q
    qualified && (backup true b).1)⟩
def joint_7370 : Article "CA:7370" :=
  ⟨onFacts together⟩
def joint_60059 : Article "CA:60059" :=
  ⟨joint_7370.rule⟩
def safe_7371 : Article "CA:7371" :=
  ⟨onFacts protectedAtRack⟩
def safe_60060 : Article "CA:60060" :=
  ⟨safe_7371.rule⟩
def mark_60062 : Article "CA:60062" :=
  ⟨onFacts falseDocs⟩
def primary_7372 : Article "CA:7372" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (paidAndCredited,exchangeApproved,otherPrimarilyLiable,stateElects) := q
    paymentByOther paidAndCredited exchangeApproved otherPrimarilyLiable stateElects)⟩
def primary_60063 : Article "CA:60063" :=
  ⟨primary_7372.rule⟩
def presumed_7373 : Article "CA:7373" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (missingFuel,rebuttal,care,conversion,aware) := q
    missing missingFuel rebuttal care conversion aware)⟩
def presumed_60064 : Article "CA:60064" :=
  ⟨presumed_7373.rule⟩
end TaxLaw.FuelSale
