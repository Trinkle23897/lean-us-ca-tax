import TaxLaw.SecondExchangeDate

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def mixedRecognized (v : Option Disposition.Book) (boot : Nat) : EstimateLine :=
  [clause (v.isSome && boot > 0) False (.signedDollars ((v.map (·.recognized)).getD 0))]
def valueInLieu (v : Option Disposition.Book) :=
  baseLine v.isSome ((v.map (·.replacementBasis)).getD 0)

def issuerExchange (x : Disposition.OwnStock × Bool) : List EstimateLine :=
  let owns := (ExchangeGainLaw.own false x).isSome
  [baseLine owns 0,
   taxLine (owns && x.1 == .moneyOrProperty) "Determine basis using §362 when applicable."]

def insuranceExchange (x : ExchangeGainLaw.Policies) : List EstimateLine :=
  let result := ExchangeGainLaw.switch false x
  let book := result.join
  let newKind := (ExchangeGainLaw.contract false x.after).join
  let oldKind := (ExchangeGainLaw.contract false x.before).join
  let sourceKind := fun (p : Disposition.Policy) =>
    taxLine (book.isSome && oldKind == some p) "Authorized direction and contract pair."
  let present := fun (p : Disposition.Policy) => oldKind == some p || newKind == some p
  [baseLine (book.isSome && x.economics.netBoot == 0) 0 ++
    missingEstimate result.isNone "Confirm applicable contract dates and classification.",
   sourceKind .life,sourceKind .endowment,sourceKind .annuity,sourceKind .qualifiedLongTermCare,
   taxLine (oldKind.isSome && newKind.isSome) "Classified both contracts.",
   taxLine (present .endowment) "Endowment may pay in full during life.",
   taxLine (present .annuity) "Annuity pays only installments during life. Disregard a qualifying LTC rider alone.",
   taxLine (present .life) "Life contract. Disregard a qualifying LTC rider alone.",
   taxLine x.foreignBar "Regulations deny nonrecognition for the foreign transfer.",
   mixedRecognized book x.economics.netBoot, valueInLieu book]

def shareholderExchange (x : ExchangeGainLaw.Equity) : List EstimateLine :=
  let v := ExchangeGainLaw.receive x
  let nonstock := [x.original,x.substituted].any (fun s => ExchangeGainLaw.classed s == .nonqualified351g)
  [baseLine (v.isSome && x.terms.netBoot == 0) 0,
   taxLine nonstock "Classify the nonqualified preferred interest as other property.",
   mixedRecognized v x.terms.netBoot,valueInLieu v]

def governmentExchange (x : Disposition.Obligation) : List EstimateLine :=
  let answer := ExchangeGainLaw.government x
  let v := answer.join
  let book := v.map (·.1)
  let debt := (v.bind (·.2.1)).getD 0
  let cap := v.bind (·.2.2)
  [baseLine (v.isSome && x.e.netBoot == 0) 0 ++
    missingEstimate answer.isNone "Verify whether an instrument is transferable.",
   missingEstimate (book.any (fun b => b.deferred > 0))
    "Resolve the former §1271(c)(2) reference before classifying gain at redemption.",
   baseLine cap.isSome (cap.getD 0),
   baseLine (v.isSome && x.nontransferable454) debt,
   baseLine (v.isSome && x.transferableBothAndOldIssuedAtLeastPar) debt,
   mixedRecognized book x.e.netBoot,valueInLieu book]

theorem excluded_preferred :
    ExchangeGainLaw.receive (ExchangeGainLaw.preferred true) = none ∧
    ExchangeGainLaw.receive (ExchangeGainLaw.preferred false) = some ⟨13000,3000,10000,30000⟩ ∧
    (ExchangeGainLaw.switch true ExchangeGainLaw.careContract) = some none := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
