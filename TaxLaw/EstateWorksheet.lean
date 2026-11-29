import TaxLaw.EstateOffsets
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

inductive Interest where
  | ownedOrDeemed (amount : Nat) | retained (r : Retention) | joint (r : JointProperty)
  | policy (r : LifePolicy) | survival (v : Survivor) | power (s : Appointment) (price : Nat)
  | lifeMarital (t : PriorQTIP)
  deriving Repr, ToJson, FromJson
def Interest.valid (v : Interest) (death : Date) := match v with
  | .retained r => modern r && r.date.stamp ≤ death.stamp
  | .joint r => shareable r
  | .policy r => r.reversionAtDeath ≤ r.policyValue
  | .survival r => validAnnuity r
  | .power t _ => !t.authority.jointOnly || t.authority.permittedJointBeneficiaryCount > 0
  | .lifeMarital t => t.allLifeInterest ≤ t.netProperty
  | .ownedOrDeemed _ => true
def includedValue : Interest → Nat
  | .ownedOrDeemed v => v | .retained r => assessRetained r | .joint r => valueJoint r
  | .policy r => lifeValue r + viaPrior r | .survival r => attributedValue r
  | .power t p => subtractPrice (estatePower t) p | .lifeMarital t => atSecondDeath t

-- Give each interest one numerical key. The alternate valuation is
-- for the *same* included interest after all necessary adjustments.
structure Appraised where
  key : Nat
  held : Interest
  earlierDisposition : Option Date
  correctedAlternate : Option Nat
  deriving Repr, ToJson, FromJson
structure Allowances where
  expense : Expense
  losses : List Loss
  charity : List Dedication
  survivor : List SpouseTransfer
  paidStateInTime : Nat
  previousGifts : List PreGift
  foreign : List PaidForeign
  foreignNetForUS : Nat
  singlePrior : Option PriorEstate
  creditedGSTCents : Nat
  deriving Repr, ToJson, FromJson
def preferences (v : Allowances) :=
  (v.charity.map charitablePortion).sum+(v.survivor.map (spouseValue false)).sum
def allDeduct (v : Allowances) :=
  preferences v+deductibleClaim v.expense+(v.losses.map netCasualty).sum+v.paidStateInTime
def reasonable (q : Allowances) (gross : Nat) :=
  preferences q ≤ gross && q.foreignNetForUS ≤ gross-preferences q &&
  q.foreign.all (fun y => y.amountSubjectThere > 0 && y.foreignCountryIncludedSitus ≤ y.amountSubjectThere) &&
  q.previousGifts.all (fun s => s.given.valid) &&
   q.singlePrior.all (fun z => z.died.valid && z.adjustedTransferorBase > 0)

structure EstateYear where
  death : Date
  domesticValuationsAndSchedulesConfirmed : Bool
  service : Service
  serviceOptOut : Bool
  unified : Unified
  estateFiling : Portability
  items : List Appraised
  giftTaxIncludible2035 : Nat
  normal : Allowances
  alternateElect : Bool
  alternate : Option Allowances
  deriving Repr, ToJson, FromJson
structure Worksheet where
  deduction : Nat
  taxable : Nat
  beforeCreditsCents : Nat
  appliedUnifiedCents : Nat
  pre77Cents : Nat
  foreignCents : Nat
  priorEstateCents : Nat
  liability : Valuation
  deriving DecidableEq, Repr, ToJson
def worksheet (y : EstateYear) (gross : Nat) (b : Allowances) : Worksheet :=
  let d := allDeduct b
  let net := taxableValue gross [d]
  let initial := imposes y.unified (eligibleDeath true y.serviceOptOut y.service) net
  let exempt := min initial (ordinaryCap y.unified)
  let us := initial-exempt
  let base := gross-preferences b
  let pre := min us (b.previousGifts.map (fun p => olderCredit p us base)).sum
  let abroad := totalForeign b.foreign (us-pre) b.foreignNetForUS base
  let v := us-pre-abroad
  let other := min v ((b.singlePrior.map (priorCredit y.death v)).getD 0)
  ⟨d,net,initial,exempt,pre,abroad,other,⟨gross,v-other,b.creditedGSTCents⟩⟩
theorem estate_credited (y : EstateYear) (q : Allowances) (gross : Nat) :
    let v := worksheet y gross q
    v.liability.creditedCh11Cents+v.appliedUnifiedCents+v.pre77Cents+
         v.foreignCents+v.priorEstateCents = v.beforeCreditsCents := by
  simp only [worksheet,totalForeign]; omega
end TaxLaw.Succession
