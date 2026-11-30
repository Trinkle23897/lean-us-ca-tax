import TaxLaw.AgriculturalAndCardTiming
import TaxLaw.Installment
namespace TaxLaw.EntityIncomeLaw
open Lean
open Accounts (Deal Kind)

structure FirstYear where
   sale : Deal
   kind : Kind
   principalBeyondDebt : Nat
   fixedPriceWithAllCharacterExclusionsAndRecaptureResolved : Bool
   deriving Repr,ToJson,FromJson

def firstYearValid (p : FirstYear) :=
    p.fixedPriceWithAllCharacterExclusionsAndRecaptureResolved && !p.kind.loss &&
    Accounts.recoverable p.sale+p.sale.homeExclusion ≤ p.sale.price &&
    p.sale.assumedDebt+p.principalBeyondDebt ≤ p.sale.price && Accounts.contract p.sale > 0

def installmentYear (s : FirstYear) :=
   if firstYearValid s then some (Accounts.firstHit (.tax s.kind s.sale s.principalBeyondDebt)) else none

theorem recapture_and_first_payment (x : FirstYear) (n : Nat) :
   installmentYear x=some n ↔ firstYearValid x ∧
    let d := x.sale
    let amount := x.principalBeyondDebt+(d.assumedDebt-Accounts.recoverable d)
    (Accounts.qualifies x.kind ∧ n=d.annualRecapture+Accounts.paidGain d amount) ∨
    (¬Accounts.qualifies x.kind ∧ n=d.annualRecapture+Accounts.profit d) := by
   simp [installmentYear,Accounts.firstHit,Accounts.assumedPayment]; grind

def fixedSale (optOut : Bool) : FirstYear :=
   ⟨⟨100000,5000,35000,1000,12000,0⟩,⟨false,true,optOut,false,false,false,false,false,false,false,false⟩,
    19000,true⟩

structure CompensationContract where
    disposedByRequisitionOrCondemnation : Bool
    contractConforms1263_015 : Bool
    contractConforms15854_1 : Bool
    paymentSatisfies24667 : Bool
    taxpayerElects24667 : Bool
    deriving Repr,ToJson,FromJson

def condemnationChoice (s : CompensationContract) :=
   let permitted := s.disposedByRequisitionOrCondemnation &&
      (s.contractConforms1263_015 || s.contractConforms15854_1) && s.paymentSatisfies24667
   (permitted,permitted && s.taxpayerElects24667)

theorem compensation_under_agreement (x : CompensationContract) (r : Bool × Bool) :
    some (condemnationChoice x) = some r ↔
    (r.1 ↔ x.disposedByRequisitionOrCondemnation ∧ x.paymentSatisfies24667 ∧
     (x.contractConforms1263_015 ∨ x.contractConforms15854_1)) ∧
    (r.2 ↔ r.1 ∧ x.taxpayerElects24667) := by
    cases r; simp [condemnationChoice]; grind

deriving instance Repr,ToJson,FromJson for Accounts.Depart, Accounts.Transfer, Accounts.Note

def remainingReport (p : Accounts.Depart) := p.ceasesCh2Or3 && p.notYetReported > 0
inductive OnDeparture where
   | noAcceleration
   | include (lastTaxableYear amount article3andArticle6Start : Nat)
   deriving Repr,DecidableEq,ToJson

/-- Prior income is reported under the installment article. The
    cemetery exception describes a transfer of the note to the
    §23701c entity. -/
def exiting (s : Accounts.Depart) : OnDeparture :=
  if remainingReport s && !Accounts.skips s then
      .include s.lastTaxYear s.notYetReported s.cessationDay else .noAcceleration

theorem last_year_income_and_interest (x : Accounts.Depart) (v : OnDeparture) :
   some (exiting x)=some v ↔
   let charge := x.ceasesCh2Or3 ∧ x.notYetReported ≠ 0 ∧
    ¬x.transfersToReorganizationPartySameChapter ∧ ¬x.nonprofitCemeteryExempt
   (¬charge ∧ v = .noAcceleration) ∨
   (charge ∧ v = .include x.lastTaxYear x.notYetReported x.cessationDay) := by
   simp [exiting,remainingReport,Accounts.skips]; grind

def noteDisposed (s : Accounts.Note) :=
   if s.gainIfPaid ≤ s.face then some (Accounts.moved s) else none

theorem disposing_of_obligation (s : Accounts.Note) (n : Int) :
   noteDisposed s=some n ↔ s.gainIfPaid ≤ s.face ∧
   let value := n + (s.face:Int)-s.gainIfPaid
   match s.disposition with
    | .deathNot691 | .liquidation337 | .spousalNotTrust => n=0
    | .sold => value=s.realized
    | .cancel true => value=max s.market s.face
    | .cancel false | .other => value=s.market := by
   cases h : s.disposition with
   | cancel kin => cases kin <;> simp [noteDisposed,Accounts.moved,h] <;> grind
   | _ => simp [noteDisposed,Accounts.moved,h] <;> grind
end TaxLaw.EntityIncomeLaw
