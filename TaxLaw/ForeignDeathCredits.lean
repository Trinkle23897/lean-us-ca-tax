import TaxLaw.TransferAssessments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

structure DeathClaimWindow where
  estateReturnFiled : Date
  timelyPetitionFinal : Option Date
  paymentExtensionExpires : Option Date
  deriving Repr, ToJson, FromJson
def claimWithinFourYears (w : DeathClaimWindow) (day : Date) :=
  w.estateReturnFiled.valid && day.valid &&
  (day.stamp ≤ (Succession.later w.estateReturnFiled 48).stamp ||
   w.timelyPetitionFinal.any (fun v => v.valid && day.stamp ≤ (Succession.plusDays v 60).stamp) ||
   w.paymentExtensionExpires.any (fun v => v.valid && day.stamp < v.stamp))

/-- One levy or separate inheritance. The first cap uses valuations from
this levy, which may differ from the federal values in Schedule P. -/
structure ForeignLevy where
  paid : Date
  claimed : Date
  taxCents : Nat
  locallyTaxed : Nat
  includedAndSituated : Nat
  deducted2053d : Nat
  currentDecedentAndProofOfAllPaymentsAndProperty : Bool
  deriving Repr, ToJson, FromJson
def eligibleLevy (w : DeathClaimWindow) (p : ForeignLevy) :=
  p.currentDecedentAndProofOfAllPaymentsAndProperty && claimWithinFourYears w p.paid &&
    claimWithinFourYears w p.claimed && p.deducted2053d ≤ p.includedAndSituated &&
    p.includedAndSituated ≤ p.locallyTaxed && p.locallyTaxed > 0
def creditedLevy (w : DeathClaimWindow) (p : ForeignLevy) : Succession.PaidForeign :=
  ⟨eligibleLevy w p,p.taxCents,p.includedAndSituated-p.deducted2053d,p.locallyTaxed⟩

/-- Exactly one entry for each country or possession. United States values
are deduplicated across levies in the country and exclude §2053(d) property
and the verified charitable/marital reductions. -/
structure DeathCountry where
  name : String
  possession : Bool
  federalNetIncluded : Nat
  taxes : List ForeignLevy
  deriving Repr, ToJson, FromJson

structure DeathAbroad where
  window : DeathClaimWindow
  taxAfter2010And2012Cents : Nat
  netEstateAfter2055And2056 : Nat
  countries : List DeathCountry
  domesticEstateSitusAndBothValuationsEstablished : Bool
  foreignNationalCoveredByProclamation : Bool
  reciprocalCredit : Bool
  reciprocalCreditRequested : Bool
  publicInterestFinding : Bool
  deriving Repr, ToJson, FromJson

def checkCountries (q : DeathAbroad) :=
  let names := q.countries.map DeathCountry.name
  q.domesticEstateSitusAndBothValuationsEstablished && q.netEstateAfter2055And2056 > 0 &&
    names.length == names.eraseDups.length && names.all (fun n => !n.isEmpty) &&
    (q.countries.map DeathCountry.federalNetIncluded).sum ≤ q.netEstateAfter2055And2056
def nationalityBar (q : DeathAbroad) :=
  q.foreignNationalCoveredByProclamation && !q.reciprocalCredit
def separateCredit (q : DeathAbroad) (country : DeathCountry) :=
  Succession.totalForeign (country.taxes.map (creditedLevy q.window))
    q.taxAfter2010And2012Cents country.federalNetIncluded q.netEstateAfter2055And2056
def creditCountries (q : DeathAbroad) :=
  if nationalityBar q then 0 else
    min q.taxAfter2010And2012Cents (q.countries.map (separateCredit q)).sum
theorem nationality_precedes_payment (q : DeathAbroad) (h : nationalityBar q) :
    creditCountries q = 0 := by simp [creditCountries,h]
theorem overseas_credit_bounded (q : DeathAbroad) :
    creditCountries q ≤ q.taxAfter2010And2012Cents := by
  unfold creditCountries
  split <;> omega

def foreignDeathRows (q : DeathAbroad) : List EstimateLine :=
  let checked := checkCountries q
  let ok := checked && !nationalityBar q
  let w := q.window
  let paid := q.countries.flatMap DeathCountry.taxes
  let verified := paid.filter (eligibleLevy w)
  let foreign := (verified.map (fun p => p.includedAndSituated - p.deducted2053d)).sum
  let us := (q.countries.map DeathCountry.federalNetIncluded).sum
  let needsProclamation := !q.reciprocalCredit && q.reciprocalCreditRequested && q.publicInterestFinding
  [installmentLine checked (creditCountries q) ++
     missingEstimate (!checked) "Check separate countries, qualifying assets, valuations and net estate.",
   numbers ok q.countries.length ++ taxLine ok "Limit each country separately.",
   installmentLine ok (paid.map (fun p => Succession.firstLimit (creditedLevy w p))).sum,
   taxLine ok "Situs there under U.S. subchapter B.",
   taxLine ok "Subject to the specified levy.",
   baseLine ok foreign ++ taxLine ok "Foreign-valued qualifying assets, summed over the levies.",
   baseLine ok (verified.map ForeignLevy.locallyTaxed).sum,
   taxLine ok "Apply the second cap within each country." ++
     q.countries.flatMap (fun t => taxLine ok t.name ++ installmentLine ok (separateCredit q t)),
   taxLine ok "Use assets situated within that country.",
   taxLine ok "Include property subject to that country's taxes.",
   baseLine ok us,baseLine ok q.netEstateAfter2055And2056,
   taxLine ok "First computation uses foreign valuations.",
   taxLine ok "Second uses federal valuations net of applicable deductions.",
   numbers ok verified.length,installmentLine ok (verified.map ForeignLevy.taxCents).sum,
   taxLine ok "Supply each payment amount and date.",
   taxLine ok "Identify and value the property taxed.",
   taxLine ok "Supply the required evidence.",
   quarterDate w.estateReturnFiled.valid (Succession.later w.estateReturnFiled 48),
   quarterDate (w.timelyPetitionFinal.any Date.valid)
     (Succession.plusDays (w.timelyPetitionFinal.getD w.estateReturnFiled) 60),
   quarterDate (w.paymentExtensionExpires.any Date.valid) (w.paymentExtensionExpires.getD w.estateReturnFiled),
   taxLine (ok && !verified.isEmpty) "Allow timely refund without interest despite §§6511 and 6512.",
   taxLine (ok && paid.any (fun p => p.deducted2053d>0)) "Omit property covered by the §2053(d) deduction.",
   numbers ok (q.countries.filter DeathCountry.possession).length,
   taxLine needsProclamation "Presidential findings.",
   taxLine (!q.reciprocalCredit) "No similar credit for U.S. citizens residing there.",
   taxLine (q.reciprocalCreditRequested && !q.reciprocalCredit) "U.S. request unfulfilled.",
   taxLine q.publicInterestFinding "Public-interest finding.",
   taxLine needsProclamation "President proclaims reciprocity condition." ++
     taxUnless checked (nationalityBar q) "Nationality does not bar the credit."]

structure ForeignRemainder where
  elected6163 : Bool
  eligibleAttributableCents : Nat
  usTaxOnInterestCents : Nat
  firstExcludedDay : Date
  paid : Date
  claimed : Date
  deriving Repr, ToJson, FromJson
def postponedForeign (x : ForeignRemainder) : List EstimateLine :=
  let ok := x.elected6163 && x.firstExcludedDay.valid && x.paid.valid && x.claimed.valid
  [installmentLine ok (Succession.paidState x.firstExcludedDay x.paid x.claimed
     (min x.eligibleAttributableCents x.usTaxOnInterestCents))]

structure DeathRecovery where
  claimedThenRecoveredCents : Nat
  assessedAfterRecomputationCents : Nat
  refundToExecutor : Bool
  ordinaryInterestBeforeReceiptCents : Nat
  paidByForeignCountryCents : Nat
  deriving Repr, ToJson, FromJson
def recoveryDutyRows (x : DeathRecovery) : List EstimateLine :=
  let recovered := x.claimedThenRecoveredCents > 0
  [taxLine recovered "Notify the Secretary. Recompute despite §6501 and pay on notice and demand." ++
   installmentLine recovered x.assessedAfterRecomputationCents ++
   installmentLine (recovered && x.refundToExecutor)
     (min x.ordinaryInterestBeforeReceiptCents x.paidByForeignCountryCents)]

def countryExample (name : String) (tax usAssets : Nat) : DeathCountry :=
  ⟨name,false,usAssets,[⟨⟨2025,9,30⟩,⟨2025,10,1⟩,tax,1000000,1000000,0,true⟩]⟩
def twoCountries : DeathAbroad :=
  ⟨⟨⟨2025,10,1⟩,none,none⟩,40000000,14990000,
    [countryExample "A" 30000000 2998000,countryExample "B" 1000000 5996000],
    true,false,true,false,false⟩
theorem unused_foreign_cap_stays_local :
    checkCountries twoCountries = true ∧
    twoCountries.countries.map (separateCredit twoCountries) = [8000000,1000000] ∧
    creditCountries twoCountries = 9000000 ∧
    checkCountries {twoCountries with countries := [countryExample "A" 1 1,countryExample "A" 1 1]} = false := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
