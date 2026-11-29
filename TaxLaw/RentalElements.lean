import TaxLaw.PrincipalTax
import TaxLaw.Leases
import TaxLaw.Resale
namespace TaxLaw.Norms
open Lean
open Leases
def buyElection : Norms.Rule :=
  ⟨.ifLead,"a purchaser acquires property in a transaction described in subdivision (a) of Section 6006.5 and leases such property",.plain,"the purchaser",.may,"elect at the time the property is first leased by him, after the effective date of this section, to pay use tax measured by the purchase price of the property"⟩
def electMT6094 : Norms.Rule :=
  ⟨.plain,"",.plain,"The election",.mustElection,"be made by reporting tax measured by the fair rental value on the return for that period, or in such other manner as the board may prescribe"⟩
def afterPaid6094 : Norms.Rule :=
  ⟨.plain,"",.plain,"Tax",.must,"thereafter be paid with the return for each reporting period, measured by the fair rental value, whether the equipment is within or without the state"⟩
def noRecall6094 : Norms.Rule :=
  ⟨.plain,"",.plain,"The election",.mayNot,"be revoked with respect to the equipment as to which it is made"⟩
def noReimbursed6094 : Norms.Rule :=
  ⟨.plain,"",.plain,"The term",.shallNotLaw,"include any reimbursement payments made by the lessee to the purchaser for such use tax"⟩

def inclusionVerdict (matchFound : Bool) :=
  if matchFound then Lists.Verdict.resolved (.test .included) else .review
def leaseEntry (r : Rental) (saleOrPurchase : Bool) (c : Contract) :=
  classify c == .lease && includesBy saleOrPurchase ⟨true,.lease r⟩
theorem listed_sale (r : Rental) (c : Contract) (a b d e f g : Bool) :
    Lists.read (.logic .includeAny) [1,2,3,4,5,6,7] (OrdinaryBase.evidenceFor
      [(1,a),(2,b),(3,d),(4,e),(5,f),(6,g),(7,leaseEntry r false c)]) =
      inclusionVerdict (a || b || d || e || f || g || (classify c == .lease && !exceptRent r)) := by
  evaluate_group
  simp [leaseEntry,includesBy,base,general,exception,inclusionVerdict,Bool.or_assoc];grind
theorem listed_purchase (r : Rental) (c : Contract) (a d e processingHere cert : Bool) :
    Lists.read (.logic .includeAny) [1,2,3,4,5] (OrdinaryBase.evidenceFor
      [(1,a),(2,includesBy true ⟨true,.workForConsumerWithSuppliedMaterials (!processingHere) cert⟩),
       (3,d),(4,e),(5,leaseEntry r true c)]) =
      inclusionVerdict (a || (!processingHere || cert) || d || e ||
           (classify c == .lease && !exceptRent r)) := by
  evaluate_group
  simp [leaseEntry,includesBy,base,general,exception,inclusionVerdict,Bool.or_assoc];grind

theorem isolated_or_successor (x : Occasional) :
    Lists.read (.logic .includeAny) [1,2,3] (OrdinaryBase.evidenceFor
     [(1,isolated x),(2,x.inActivityAndTransfer.any Transport.intact),
      (3,x.producerOfHaySellingOtherProperty && !x.seriesWouldRequirePermitWithoutHay)]) =
      inclusionVerdict (occasional x) := by
  evaluate_group
  simp [inclusionVerdict,occasional,Bool.or_assoc];grind

theorem purchase_choice (x : Leases.Election) (first : x.firstLeasingByThisPersonAfterEffective)
    (owner : x.originalPurchaserOrTransfereeUnderB) (video : !x.videoDisqualified) :
    let bought := x.originalPurchaseUnder6006point5a
    Quoted.interpret (.directive buyElection) (some true) (conveyed (some bought) none) =
      yesEntry .permit bought ∧ allowed x = bought ∧
    verdict (candidates .permit .sufficient (some true)) false = .unresolved := by
  refine ⟨sufficient_effect buyElection .ifLead _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_,rfl⟩
  simp [allowed,first,owner,video]

theorem truck_designation (t : Truck) :
    (mobile (.truck t) = false ↔ t.registrableMotorTruck ∧ t.manufacturerWeightPounds ≤ 24000 ∧
      t.principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty ∧
      t.days ≤ 31 ∧ t.identifiedAsRequiredByBoard) ∧
    exceptType (.transport (.truck t) true) = !oneWay t := by
  simp [mobile,oneWay,exceptType,and_assoc]

theorem transferor_needed (x : Rental) (ordinary : x.predecessor = .other) :
    acquisitionTax x = (x.sameFormAtLessor && x.lessorPaidSalesReimbursementOrUseBasedOnPurchase) ∧
    (x.privateVideoCassetteTapeDiscWithoutRights → exceptRent x = exceptType x.goods) := by
  simp [acquisitionTax,ordinary,exceptRent];grind
end TaxLaw.Norms
