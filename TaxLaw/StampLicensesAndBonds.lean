import TaxLaw.FiniteTaxReference
import TaxLaw.FiscalStamps

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Disputes.Recipient
deriving instance Repr, ToJson, FromJson for Disputes.UnusedStamp
structure StampStock where
  recipient : Disputes.Recipient
  postClass : Nat
  soldDollars : Nat
  missingDollars : Nat
  countySeat : Bool
  certified : Bool
  bondRequired : Bool
  deriving Repr, ToJson, FromJson

structure RedemptionRequest where
  stamps : Disputes.UnusedStamp
  returnedOrExplained : Bool
  historyRequired : Bool
  historyProved : Bool
  fraudOrMathError : Bool
  deriving Repr, ToJson, FromJson

structure LicenseTest where
  business : Bool
  forProfit : Bool
  foreignItemsCollectedAsSpecified : Bool
  licensed : Bool
  deriving Repr, ToJson, FromJson

structure RegisterTest where
  specialTaxTrade : Bool
  exempt4905 : Bool
  firm : Bool
  registered : Bool
  deriving Repr, ToJson, FromJson

structure SecurityPosted where
  required : Bool
  appeal7485 : Bool
  regulationFormSurety : Bool
  compliantTreasuryDeposit : Bool
  deriving Repr, ToJson, FromJson

def stampOffice (x : StampStock) :=
  x.recipient == .postmasterGeneral &&
    (x.postClass == 1 || x.postClass == 2 ||
      ((x.postClass == 3 || x.postClass == 4) && (x.countySeat || x.certified)))
def allowStampClaim (x : RedemptionRequest) :=
  x.stamps.purchasedFromGovernment.valid && x.stamps.claimFiled.valid &&
    Disputes.mayRedeem x.stamps && x.returnedOrExplained && (!x.historyRequired || x.historyProved)
def redeemByDate : RedemptionRequest :=
  ⟨⟨⟨2022,6,1⟩,⟨2025,6,1⟩,true,true,200,10⟩,true,true,true,false⟩

inductive StampOrBond where
  | ref (source : String)
  | design (delegated instructions : Bool)
  | stock (advance keepAtOffice mayBond : Bool) (monthlyDollars : Nat)
  | claim (canReplace : Bool) (refundLimit : Nat) (finalOnMerits : Bool)
  | license (obligated missing : Bool)
  | register (obligated nameMembers missing : Bool)
  | security (alternativeAvailable sufficient : Bool)
  deriving Repr, DecidableEq, ToJson
def stampSupply (x : StampStock) : StampOrBond :=
  let dep := x.recipient == .designatedDepositary
  .stock (dep || x.recipient == .postmasterGeneral) (stampOffice x || dep) dep
    (if dep && x.bondRequired then x.soldDollars+x.missingDollars else 0)
def needLicense7001 (x : LicenseTest) :=
  (x.business || x.forProfit) && x.foreignItemsCollectedAsSpecified

def stampDesignValue (x : Bool) : StampOrBond :=
  .design x x

def stampProvisionValue (x : StampStock) : StampOrBond :=
  stampSupply x

def stampCustodyValue (x : StampStock) : StampOrBond :=
  stampSupply x

def redeemStampsValue (x : RedemptionRequest) : StampOrBond :=
  let qualifies := allowStampClaim x
  .claim qualifies (if qualifies then x.stamps.value-x.stamps.originalDiscount else 0) (!x.fraudOrMathError)

def stampChapterValue (x : Fin 3) : StampOrBond :=
  .ref (["chapter 51","chapter 53","chapter 52"][x.val]?.getD "")

def foreignCouponsValue (x : LicenseTest) : StampOrBond :=
  .license (needLicense7001 x) (needLicense7001 x && !x.licensed)

def businessRegisterValue (x : RegisterTest) : StampOrBond :=
  let obliged := x.specialTaxTrade || x.exempt4905
  .register obliged (x.specialTaxTrade && x.firm) (obliged && !x.registered)

def registrationRoutesValue (x : Fin 6) : StampOrBond :=
  .ref (["5802, 5841, and 5861","4412","4101","5124","7272","7262"][x.val]?.getD "")

def securityFormValue (x : SecurityPosted) : StampOrBond :=
  let covered := x.required && !x.appeal7485
  .security covered (covered && (x.regulationFormSurety || x.compliantTreasuryDeposit))

def bondRoutesValue (x : Fin 11) : StampOrBond :=
  .ref (["6165","6863","7485","6672(b)","6165","6325(a)(2)","7324(3)","6336","7325(3)","905(c)","generally subtitle E"][x.val]?.getD "")


theorem unused_stamp_third_anniversary :
    redeemStampsValue redeemByDate = .claim true 190 true ∧
    allowStampClaim {redeemByDate with stamps := {redeemByDate.stamps with claimFiled := ⟨2025,6,2⟩}} = false :=
  by decide +kernel

def stampDesignRows (x : Bool) : TradeRows :=


  [[traceIf x "May establish, renew or replace stamps"],
   [traceIf x "Prepare, supply and distribute dies, stamps and instructions"]]

def stampProvisionRows (x : StampStock) : TradeRows :=
  let dep := x.recipient == Disputes.Recipient.designatedDepositary
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf (x.recipient != .other) "Without prepayment"],
   [traceIf (stampOffice x) "Keep on sale at post office"],
   [ok (stampOffice x && x.countySeat)],
   [ok (stampOffice x && x.certified)],
   [traceIf dep "Keep on sale at depositary"]]

def stampCustodyRows (x : StampStock) : TradeRows :=
  let dep := x.recipient == Disputes.Recipient.designatedDepositary

  [[valueIf (dep && x.bondRequired) (x.soldDollars+x.missingDollars), traceIf dep "Sureties, monthly settlement and unsold returns on demand"],
   [checkIf dep "Safekeeping regulations"]]

def redeemStampsRows (x : RedemptionRequest) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (Disputes.mayRedeem x.stamps)],
   [valueIf (allowStampClaim x) (x.stamps.value-x.stamps.originalDiscount), traceIf (allowStampClaim x) "Or replace stamps"],
   [dateIf true (Procedure.months x.stamps.purchasedFromGovernment 36)],
   [traceIf (!x.fraudOrMathError) "Decision final for accounting officer"]]

def stampChapterRows (x : Fin 3) : TradeRows :=
  let v := stampChapterValue x

  [[checkIf true (match v with | .ref s => s | _ => "")],
   [checkIf (x.val == 0) "chapter 51"],
   [checkIf (x.val == 1) "chapter 53"],
   [checkIf (x.val == 2) "chapter 52"]]

def foreignCouponsRows (x : LicenseTest) : TradeRows :=


  [[traceIf (needLicense7001 x) "License and information regulation"],
   [checkIf (needLicense7001 x && !x.licensed) "§7231"]]

def businessRegisterRows (x : RegisterTest) : TradeRows :=


  [[traceIf x.specialTaxTrade "Register name, residence, activity and place", traceIf (x.specialTaxTrade && x.firm) "Include members and residences"],
   [traceIf x.exempt4905 "Register as regulated"]]

def registrationRoutesRows (x : Fin 6) : TradeRows :=


  [[checkIf (x.val == 0) "5802, 5841, and 5861"],
   [checkIf (x.val == 1) "4412"],
   [checkIf (x.val == 2) "4101"],
   [checkIf (x.val == 3) "5124"],
   [checkIf (x.val == 4) "7272"],
   [checkIf (x.val == 5) "7262"]]

def securityFormRows (x : SecurityPosted) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let applicable := x.required && !x.appeal7485

  [[ok applicable],
   [ok (applicable && x.regulationFormSurety)],
   [ok (applicable && x.compliantTreasuryDeposit)]]

def bondRoutesRows (x : Fin 11) : TradeRows :=


  [[checkIf (x.val == 0) "6165"],
   [checkIf (x.val == 1) "6863"],
   [checkIf (x.val == 2) "7485"],
   [checkIf (x.val == 3) "6672(b)"],
   [checkIf (x.val == 4) "6165"],
   [checkIf (x.val == 5) "6325(a)(2)"],
   [checkIf (x.val == 6) "7324(3)"],
   [checkIf (x.val == 7) "6336"],
   [checkIf (x.val == 8) "7325(3)"],
   [checkIf (x.val == 9) "905(c)"],
   [checkIf (x.val == 10) "generally subtitle E"]]

inductive FiscalFormalitiesQuestion where
  | stampDesign (facts : Bool)
  | stampProvision (facts : StampStock)
  | stampCustody (facts : StampStock)
  | redeemStamps (facts : RedemptionRequest)
  | stampChapter (facts : Fin 3)
  | foreignCoupons (facts : LicenseTest)
  | businessRegister (facts : RegisterTest)
  | registrationRoutes (facts : Fin 6)
  | securityForm (facts : SecurityPosted)
  | bondRoutes (facts : Fin 11)
  deriving Repr, ToJson, FromJson

def fiscalFormalitiesPlan : FiscalFormalitiesQuestion → Plan TradeEffect
  | .stampDesign x => ⟨"US:6801",stampDesignRows x⟩
  | .stampProvision x => ⟨"US:6802",stampProvisionRows x⟩
  | .stampCustody x => ⟨"US:6803",stampCustodyRows x⟩
  | .redeemStamps x => ⟨"US:6805",redeemStampsRows x⟩
  | .stampChapter x => ⟨"US:6808",stampChapterRows x⟩
  | .foreignCoupons x => ⟨"US:7001",foreignCouponsRows x⟩
  | .businessRegister x => ⟨"US:7011",businessRegisterRows x⟩
  | .registrationRoutes x => ⟨"US:7012",registrationRoutesRows x⟩
  | .securityForm x => ⟨"US:7101",securityFormRows x⟩
  | .bondRoutes x => ⟨"US:7103",bondRoutesRows x⟩

abbrev fiscalFormalitiesRule := readPlan fiscalFormalitiesPlan
theorem fiscalFormalities_cases (k : String) (x : FiscalFormalitiesQuestion) (v : Judgments TradeEffect) :
    resolve (fiscalFormalitiesRule k) x = some v ↔ permits (fiscalFormalitiesRule k) x v :=
  prescribed_effect _ _ _

def fiscalFormalitiesAnswer (x : FiscalFormalitiesQuestion) :=
  some (match x with
    | .stampDesign q => stampDesignValue q
    | .stampProvision q => stampProvisionValue q
    | .stampCustody q => stampCustodyValue q
    | .redeemStamps q => redeemStampsValue q
    | .stampChapter q => stampChapterValue q
    | .foreignCoupons q => foreignCouponsValue q
    | .businessRegister q => businessRegisterValue q
    | .registrationRoutes q => registrationRoutesValue q
    | .securityForm q => securityFormValue q
    | .bondRoutes q => bondRoutesValue q)

def fiscalFormalitiesCalcRule (k : String) (x : FiscalFormalitiesQuestion) : Option (Resolution StampOrBond) := do
  let ok : Bool := match x with
    | .stampDesign _ => k == "US:6801"
    | .stampProvision _ => k == "US:6802"
    | .stampCustody _ => k == "US:6803"
    | .redeemStamps _ => k == "US:6805"
    | .stampChapter _ => k == "US:6808"
    | .foreignCoupons _ => k == "US:7001"
    | .businessRegister _ => k == "US:7011"
    | .registrationRoutes _ => k == "US:7012"
    | .securityForm _ => k == "US:7101"
    | .bondRoutes _ => k == "US:7103"
  guard ok
  let r ← fiscalFormalitiesAnswer x
  return .onlyWhen true r r

theorem fiscalFormalitiesCalc_exact (k : String) (x : FiscalFormalitiesQuestion) (r : StampOrBond) :
    resolve (fiscalFormalitiesCalcRule k) x = some r ↔ permits (fiscalFormalitiesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
