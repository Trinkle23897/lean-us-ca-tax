import TaxLaw.TradeSource
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Inflow Divided Receipt Service)

structure ReceiptAllocation where
  item : Inflow
  directlyDomestic : Nat
  directlyForeign : Nat
  nonallocableIncludingStandard : Nat
  domesticExpenseShare : Markets.Fraction
  other871i3ForeignBranchInterest : Bool := false
  foreignPayerOfServices : Bool := false
  noGrossBeforeDividendYear : Bool := false
  basesAndAllocationMethodVerified : Bool
  deriving Repr, ToJson, FromJson
def splitReceipt (x : ReceiptAllocation) (forCredit : Bool) : Option Divided :=
  if x.basesAndAllocationMethodVerified && x.domesticExpenseShare.valid
  then International.generalSource x.item forCredit else none
def sourceBalances (x : ReceiptAllocation) (r : Divided) : Int × Int :=
  let us := International.weight x.nonallocableIncludingStandard x.domesticExpenseShare
  ((r.domestic:Int)-x.directlyDomestic-us,
   (r.foreign:Int)-x.directlyForeign-((x.nonallocableIncludingStandard:Int)-us))
theorem source_deductions_once (x : ReceiptAllocation) (r : Divided) :
    (sourceBalances x r).1 + (sourceBalances x r).2 =
      (r.domestic:Int)+r.foreign-x.directlyDomestic-x.directlyForeign-x.nonallocableIncludingStandard := by
  simp only [sourceBalances]
  omega

def domesticReceiptRows (x : ReceiptAllocation) : List Finding :=
  let a := x.item.item
  let s := splitReceipt x false
  let f := splitReceipt x true
  let ok := s.isSome && f.isSome
  let gross := (s.getD ⟨0,0⟩).domestic
  let us := fun (kind : Bool) => amountIf (ok && kind) gross
  let interest := a matches .interest ..
  let branch := a matches .interest _ _ true _
  let div := a matches .foreignDividend ..
  let service : Service := match a with
    | .wages _ w => w
    | _ => ⟨false,0,0,false,false⟩
  let wages := ok && (a matches .wages true _)
  let payer := wages && service.eligibleForeignPayerOrForeignOffice
  let sub := match a with
    | .foreignDividend d => d.treatedDomestic243e
    | _ => 0
  let credit := (f.getD ⟨0,0⟩).domestic
  let owned := match a with
    | .foreignDividend d => d.owned20
    | _ => false
  let train := a matches .railStock ..
  [us true ++ reviewIf (!ok) "Check gross income, wages, asset source, required ratios and whether the railroad rule applies.",
   us interest,us branch,
   instructionIf (branch && !x.other871i3ForeignBranchInterest) "Foreign commercial-bank branch deposit.",
   instructionIf (branch && x.other871i3ForeignBranchInterest) "Qualifying §871(i)(3)(B) foreign-branch amount.",
   us (a matches .interest _ _ _ true),
   us (div || (a matches .residentDividend | .discDividend ..)),us (a matches .residentDividend),
   amountIf (ok && div) (gross-sub) ++ amountIf (ok && div) (credit-sub),
   amountIf (ok && div) sub,us (a matches .discDividend ..),ratioIf (ok && owned) 100 65,
   us (a matches .wages ..),countIf (wages && service.nonresidentTemporary) service.calendarDays,
   amountIf wages service.totalForLaborInUS,
   instructionIf (payer && International.shortService service) "Temporary personal service exception applies.",
   instructionIf (payer && x.foreignPayerOfServices) "Foreign payer without a U.S. business.",
   instructionIf (payer && !x.foreignPayerOfServices) "Work for qualifying overseas office of a U.S. payer.",
   instructionIf (wages && service.nonresidentTemporary && service.crewWithEligibleForeignVessel)
     "Qualifying nonresident foreign-vessel crew member.",
   us (a matches .rentOrRoyalty ..),us (a matches .realty ..),us (a matches .inventoryPurchased ..),
   us (a matches .underwriting ..),us (a matches .underwriting true _),us (a matches .underwriting false true),
   us (a matches .socialSecurity),us (a matches .debtGuarantee ..),us (a matches .debtGuarantee true _),
   us (a matches .debtGuarantee false true),
   balanceIf ok (sourceBalances x (s.getD ⟨0,0⟩)).1 ++
     instructionIf ok "Allocate nonclass expenses ratably, including the standard deduction of nonitemizers.",
   instructionIf (ok && div && x.noGrossBeforeDividendYear) "Use the dividend-payment year as the measuring period.",
   us train,us (a matches .railStock true _ _),us (a matches .railStock _ true _),us train,
   instructionIf (a matches .railStock _ _ true) "Controlled-group lease exception. Source under other rules.",
   instructionIf (ok && International.railsBarCredit x.item) "Deny §901 credit on rolling stock.",
   us (a matches .interest _ true _ _)]

def foreignReceiptRows (x : ReceiptAllocation) : List Finding :=
  let a := x.item.item
  let s := splitReceipt x false
  let f := splitReceipt x true
  let ok := s.isSome && f.isSome
  let other := fun (kind : Bool) => amountIf (ok && kind) (s.getD ⟨0,0⟩).foreign
  [other true ++ reviewIf (!ok) "Check the classification and allocation under §861.",
   other (a matches .interest ..),other (a matches .foreignDividend .. | .discDividend ..) ++
     amountIf (ok && (a matches .foreignDividend ..)) (f.getD ⟨0,0⟩).foreign,
   other (a matches .wages false _),other (a matches .rentOrRoyalty false),
   other (a matches .realty false _),other (a matches .inventoryPurchased false),
   other (a matches .underwriting false false),other (a matches .realty true true),
   other (a matches .debtGuarantee false false),
   balanceIf ok (sourceBalances x (s.getD ⟨0,0⟩)).2 ++
     instructionIf ok "Allocate otherwise unassigned expenses including the standard deduction ratably."]

def allocatedDividend (priorUS : Nat) : ReceiptAllocation :=
  {item := ⟨80000,.foreignDividend ⟨⟨priorUS,100⟩,0,false,6500,true⟩⟩,
   directlyDomestic := 0,directlyForeign := 2000,nonallocableIncludingStandard := 4000,
   domesticExpenseShare := ⟨1,4⟩,basesAndAllocationMethodVerified := true}
theorem two_dividend_source_bases :
    splitReceipt (allocatedDividend 25) false = some ⟨20000,60000⟩ ∧
    splitReceipt (allocatedDividend 24) false = some ⟨0,80000⟩ ∧
    splitReceipt (allocatedDividend 25) true = some ⟨10000,70000⟩ := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
