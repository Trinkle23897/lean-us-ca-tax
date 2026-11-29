import TaxLaw.RecognitionOfOptionSales
import TaxLaw.TaxOnRecognizedInvestments
namespace TaxLaw.MinimumLaw
open Lean
open ISO (Disposed)
open StockExclusionLaw (Return8960 investment)

def entries (p : OptionYears) :=
  p.year1.shares.sales2025.map (summaryOfSale p.year1.shares)

def pay (sales : List Disposed) := (sales.map Disposed.wages).sum

def capital (amt : Bool) (sales : List Disposed) :=
  (sales.map (if amt then Disposed.amtGain else Disposed.gain)).sum

def annualGain (amt : Bool) (sales : List Disposed) := max (-3000) (capital amt sales)

def remainingLoss (amt : Bool) (sales : List Disposed) := (-capital amt sales - 3000).toNat

def wageLimit (p : OptionYears) : Nat := if p.year1.marriedJoint then 250000 else 200000
def payrollTax (p : OptionYears) := (9*(p.wages2025 - wageLimit p)+500)/1000

def sold8960 (p : OptionYears) (sales : List Disposed) : Return8960 :=
  let net := annualGain false sales
  (.filer (filed p.year1) (p.wages2025+pay sales+net) 0 0, ⟨[⟨.disposition net .investment,false⟩],0⟩)

def gainCharacter (sales : List Disposed) (amt : Bool) : Capital.Gains :=
  ⟨capital amt (sales.filter (fun d => !d.longTerm)), capital amt (sales.filter (·.longTerm))⟩

def personalAssessment (p : OptionYears) (v : Personal.Output) : Alt.Assessment :=
  let sales := v.events.option.sales
  let sheet := fun (amt : Bool) => TaxCode.Forms.ScheduleD.Inputs.mk
    (filed p.year1) v.federal.line.taxableIncome 0 (gainCharacter sales amt).ncg 0 0
  ⟨.individual (p.wages2025 + annualGain true sales) 0 (sheet false) (sheet true),
   (Capital.regular (sheet false)).toNat, 0, 0, 0⟩

def personalAmounts (v : Personal.Output) : BaseAmounts :=
  ⟨v.federal.audit.netTentative.toNat, v.federal.line.regularTax.toNat, v.federal.line.amt.toNat⟩

def residentSale (p : OptionYears) (v : Personal.Output) : ResidentBasis :=
  ⟨filed p.year1,p.wages2025,annualGain true v.events.option.sales,none⟩

def inBothBooks (p : OptionYears) (v : Personal.Output) (h : History.Closing) :=
  let sales := v.events.option.sales
  let r := h.to2026
  splitGrant p.year1.shares == some (p.year1.shares.firstExercisableShares,0) &&
  (entries p).map listSale == sales.map some &&
  v.federal.line.agi == p.wages2025 + pay sales + annualGain false sales &&
  v.federal.audit.rawAMTI == p.wages2025 + annualGain true sales &&
  v.california.worldAGI == v.federal.line.agi && v.california.worldAMTI == v.federal.audit.rawAMTI &&
  r.federal.short + r.federal.long == remainingLoss false sales && r.california == remainingLoss false sales &&
  r.federalAMT.short + r.federalAMT.long == remainingLoss true sales && r.californiaAMT == remainingLoss true sales &&
  investment (sold8960 p sales) == ((capital false sales).toNat, v.federal.line.niit) &&
  v.federal.line.additionalMedicare == (payrollTax p : Int) &&
  allOf55 (personalAssessment p v) == some (personalAmounts v) &&
  residentTMT (residentSale p v) == v.california.source.tmt

/-- Show the return only after the line amounts agree with each
    transaction and the four separate loss accounts in the new year. -/
def fromShares (p : OptionYears) : Except String Personal.Output := do
  let v ← soldAndHeld p
  if v.transition?.any (inBothBooks p v) then .ok v
  else .error "Review the disposition wages, capital gains, loss balances and additional tax."

def AnnualBooks (p : OptionYears) (v : Personal.Output) :=
  returnFits p ∧ Personal.calculate (combined p) = .ok v ∧
  ∃ h,v.transition? = some h ∧ reconcile p v h ∧ inBothBooks p v h

theorem two_books_with_carry (p : OptionYears) (v : Personal.Output) :
    fromShares p = .ok v ↔ AnnualBooks p v := by
  have agree : fromShares p = .ok v ↔
      soldAndHeld p = .ok v ∧ v.transition?.any (inBothBooks p v) := by
    cases q : soldAndHeld p <;> simp [fromShares, q, Bind.bind, Except.bind] <;> grind
  rw [agree,balances_required]
  unfold OnBoth AnnualBooks
  cases v.transition? <;> simp <;> grind

theorem taxable_on_regular_sales (p : OptionYears) (s : List Disposed) :
    let agi := (p.wages2025 + pay s : Nat) + annualGain false s
    let net := (capital false s).toNat
    investment (sold8960 p s) = (net, (38*(min net (agi-wageLimit p).toNat : Nat)+500:Int)/1000) := by
  have net : (annualGain false s).toNat = (capital false s).toNat := by
    unfold annualGain
    omega
  have limit : PersonalLaw.personalLimit (filed p.year1) = wageLimit p := by
    unfold filed wageLimit; split <;> rfl
  simp [investment, sold8960, Investment.net, Investment.income, Investment.includible, net,
        StockExclusionLaw.smaller_excess, StockExclusionLaw.taxedAmount, limit]

def twoDispositions : OptionYears :=
  let p := saleProceeds 14 250
  let lots := [⟨⟨2025,3,13⟩,500,125000⟩, ⟨⟨2025,3,14⟩,250,140000⟩]
  {p with year1 := {p.year1 with shares := {p.year1.shares with sales2025 := lots}}}
end TaxLaw.MinimumLaw
