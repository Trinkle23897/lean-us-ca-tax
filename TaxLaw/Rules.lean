import TaxLaw.Return
import TaxLaw.Market
import TaxLaw.Wealth
import TaxLaw.Community
import TaxLaw.Time

/-! Propositions about the implementations used by the calculator.
    Each clauses judgment assigns an outcome to the no-trigger branch,
    the ordinary branch, and the overriding branch. It quantifies over
    all typed inputs under the stated hypotheses. The selection of a
    particular legal reading and its domain remains subject to review. -/
namespace TaxLaw.Rules

variable {α : Type}

def Clauses (trigger overrides : Prop) (outside ordinary special result : α) : Prop :=
  (¬trigger → result = outside) ∧
  (trigger → ¬overrides → result = ordinary) ∧
  (trigger → overrides → result = special)

theorem determinate (a e : Prop) (u v w x y : α)
    (p : Clauses a e u v w x) (q : Clauses a e u v w y) : x = y := by
  unfold Clauses at p q
  by_cases h : a
  · by_cases k : e
    · exact (p.2.2 h k).trans (q.2.2 h k).symm
    · exact (p.2.1 h k).trans (q.2.1 h k).symm
  · exact (p.1 h).trans (q.1 h).symm

/-- §422(c)(2), sale with recognizable loss. The disqualifying
    compensation inclusion is capped by the positive realized gain. -/
theorem option_wages (qualified long same : Bool) (basis spread proceeds : Nat) :
    Clauses (qualified = false) (proceeds < basis + spread) 0 spread
      (proceeds - basis) (ISO.dispose qualified long same basis spread proceeds).wages := by
  cases qualified <;> simp [Clauses, ISO.dispose] <;> omega

theorem eligible_gain (total limit : Nat) (t : QSBS.Tier) (old : Bool) :
    Clauses (t ≠ .unavailable) (limit < total) 0 total limit
      (QSBS.split total limit t old).eligible := by
  cases t <;> simp [Clauses, QSBS.split] <;> omega

theorem education_distribution (r : Early.Withdrawal) (expenses : Nat)
    (relevant : r.exception = .qualifiedEducation expenses) :
    Clauses (Early.underAge r) (r.account ≠ .employeePlan) 0 r.included
      (r.included - expenses) (Early.assess r).federalBase := by
  simp only [Clauses, Early.assess, Early.exempt, relevant]
  by_cases a : Early.underAge r <;> by_cases b : r.account = .employeePlan <;> simp [a,b] <;> omega

theorem care_period (p : Home.Occupant) :
    Clauses (p.incapableOfSelfCare = true) (p.usedWhileOwned ≥ 12)
      p.livedMonths p.livedMonths (p.livedMonths+p.licensedCareWhileOwned) (Home.residence p) := by
  unfold Home.residence Clauses; split <;> simp_all <;> grind

theorem prior_sale (ca : Bool) (months : Nat) (p : Home.Occupant) :
    Clauses (Home.full ca months p = false) (p.reason ≠ .none) 24 0
      (min 24 (min months (min (Home.residence p) p.sincePreviousExclusion)))
      (Home.numerator ca months p) := by
  by_cases a : Home.full ca months p = false <;> by_cases b : p.reason = .none <;>
    simp [Clauses, Home.numerator, a,b]

theorem foreign_wages (w : Foreign.Worker) :
    let cap := (130000*w.qualifyingDays2025+182)/365
    Clauses (w.foreignTaxHome = true ∧ Foreign.meets w.test = true ∧ w.qualifyingDays2025 ≤ 365)
      (cap < w.foreignWagesInPeriod) 0 w.foreignWagesInPeriod cap (Foreign.wagesExcluded w) := by
  simp only [Clauses, Foreign.wagesExcluded, Foreign.limit]
  split <;> simp_all [and_assoc] <;> grind

theorem capital_loss (f : TaxCode.Individual.Filing) (g : Capital.Gains) :
    let sum := g.short+g.long
    Clauses (sum < 0) (f = .mfs) sum (max (-3000) sum) (max (-1500) sum) (g.taxed f) := by
  by_cases a : f = .mfs <;> simp [Clauses, Capital.Gains.taxed, Capital.lossLimit, a] <;> omega

theorem prior_minimum_credit (credit regular tmt : Int) (h : 0 ≤ credit) :
    Clauses (regular > tmt) (credit > regular-tmt) 0 credit
      (regular-tmt) (Capital.minimumCredit credit regular tmt) := by
  unfold Clauses Capital.minimumCredit; omega

theorem prior_protection (p : Payments.Prior) (d : Payments.Deposits)
    (sep : Bool) (agi : Int) (current : Nat) (prev : d.prior = some p) :
    Clauses (p.filed = true ∧ p.yearOfTwelveMonths = true) (agi ≥ if sep then 500000 else 1000000)
      (90*current) (min (90*current) (Payments.priorCents sep p)) (90*current)
      (Payments.safeCents .california sep agi current d) := by
  simp only [Clauses, Payments.safeCents, prev]
  split <;> (try split) <;> simp_all <;> grind

theorem corporate_loss (base old recent : Nat) :
    let cap := (4*(base-old)+2)/5
    Clauses (base > old) (recent > cap) 0 recent cap (Corp.applyNOL base old recent).recent := by
  simp only [Clauses, Corp.applyNOL, Corp.eighty]; omega

theorem beat_rate (large : Bool) (e : Corp.Erosion) (ti : Int) (net : Nat) :
    let amount := (ti + e.benefits + e.nolBenefit).toNat
    Clauses (large = true ∧ e.denominator > 0 ∧
          (if e.bankDealerClass then 2 else 3)*e.denominator ≤ 100*e.benefits)
      (e.bankDealerClass = true) 0 ((10*amount+50)/100-net)
      ((11*amount+50)/100-net) (Corp.beat large e ti net) := by
  simp only [Clauses, Corp.beat, Corp.beatSubject]; split <;>
    (try split) <;> simp_all [and_assoc] <;> grind

theorem minimum_franchise (a : Corp.Activities) (does : Bool) :
    Clauses (does = true ∨ a.incorporatedHere = true ∨ a.qualifiedHere = true)
      (Corp.shortYear a = true ∨ Corp.firstYear a = true)
      (0 : Int) 800 0 (California.Enterprise.minimum (Corp.status a does)) := by
  unfold Corp.status Clauses
  split <;> (try split) <;> (try split) <;> simp_all [California.Enterprise.minimum] <;> grind

theorem pte_election (e : PassThrough.EntityElection) :
    Clauses (PassThrough.entityEligible e = true ∧ e.timelyOriginalElection = true)
      (e.firstPaidByApplicableJuneDeadline < 1000 ∨
        2*e.firstPaidByApplicableJuneDeadline < e.previousTax)
      none (some (California.portion (e.members.map PassThrough.consentingAmount).sum 930))
      none (PassThrough.elective e) := by
  unfold Clauses PassThrough.elective California.Enterprise.pte2025
  split <;> simp_all <;> grind

theorem shipment (p : Retail.Price) :
    Clauses (p.separatelyStatedDirectShipment = true)
      (p.retailerTransportOrDeliveredPrice = true ∧ p.afterSale = false)
      0 (min p.freight p.reasonableChargeOrCarrierCost) 0 (Retail.freightExclusion p) := by
  unfold Clauses Retail.freightExclusion; split <;> simp_all <;> grind

theorem hot_prepared (t : Retail.FoodKind) (heated warm separate : Bool) :
    Clauses (heated = true ∧ warm = true)
      (separate = true ∧ (t = .bakery ∨ t = .beverage)) false true false
      (Retail.hot t heated warm separate) := by
  simp [Clauses,Retail.hot]; grind

theorem food (f : California.Sales.Food) :
    Clauses (f.eligibleFood = true ∧ f.servedMeal = false ∧ f.tableService = false ∧
        f.driveIn = false ∧ f.nonExceptedAdmission = false ∧ f.taxableHot = false)
      (f.suitableOnPremises = true ∧ 5*f.foodReceipts > 4*f.grossReceipts ∧
        5*f.retailInSpecifiedCategories > 4*f.retailFoodSales ∧ f.separateAccountingElection = false)
      false true false (California.Sales.foodExempt f) := by
  unfold Clauses
  simp only [California.Sales.foodExempt, ← Bool.not_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  grind

theorem platform (m : Retail.Marketplace) :
    Clauses (Retail.facilitator m = true ∧
      (m.registeredOrRequiredIndependently = true ∨ Retail.stateNexus m.nexus = true ∨
        m.nexus.registeredVoluntarily = true))
      (m.saleOfUnrelatedSeller = true ∧ m.sellerMisinformationCausedUnderpayment = true ∧
        m.departmentAcceptsShowingOfReasonableEffort = true) false true false
      (Retail.marketplaceRetailer m) := by
  simp [Clauses, Retail.marketplaceRetailer, Retail.relieved, and_assoc, or_assoc]; grind

theorem transfer (t : Realty.Transfer) (base : Nat) :
    Clauses (t.presentInterest = true ∧ t.beneficialUse = true ∧ t.substantiallyFee = true ∧
        t.exception = .none)
      ((t.claim.map (Realty.award t.date)).getD .unavailable = .retroactive)
      t.oldFactored t.fullCash base (Realty.value t base).transferDateBase := by
  rw [← Realty.transfer_conditions]
  by_cases a : Realty.presumptive t = true <;> simp [Clauses, Realty.value, a]; grind

theorem family_home (t : Date) (c : Realty.Claim) :
    let timely := Realty.timely t c = true ∧ Realty.timelyResidence t c = true
    Clauses (c.certifiedNoCompetingBaseTransfer = true ∧ Realty.family c.parties = true ∧
        Realty.used t c.premises = true) (¬timely)
      .unavailable .retroactive
      (if Realty.beforeEnd c (Realty.lastFiling c) then .prospective (Realty.prospectiveYear t c)
        else .unavailable) (Realty.award t c) := by
  simp only [Clauses, Realty.award]; split <;> (try split) <;> (try split) <;>
    simp_all [and_assoc] <;> grind

theorem fire_extension (t filed : Date) (c : Realty.Claim) (n : Nat) :
    Clauses (c.wildfire.any (Realty.fireConditions t) = true ∧
        c.mailedSupplementalOrEscape.any (fun d => ISO.within d n filed) = true)
      (c.claimDate.stamp ≥ 20310101 ∨ filed.stamp ≥ 20310101)
      false true false (Realty.extension t c n filed) := by
  simp [Clauses,Realty.extension]; grind

theorem replacement (x : Realty.Move) :
    Clauses (x.ageAtSale ≥ 55 ∨ x.severelyPermanentlyDisabled = true ∨
        x.disaster.any Realty.victim = true)
      (3 ≤ x.priorAgeOrDisabilityTransfers ∧ x.disaster.any Realty.victim = false)
      false true false (Realty.claimant x) := by
  simp [Clauses, Realty.claimant]; grind

theorem homeowners (owns veteran : Bool) (use : Realty.Occupation) (time : Realty.FilingTime) :
    Clauses (owns = true ∧ Realty.occupied use = true) (veteran = true)
      .none (Realty.filingExemption time) .none (Realty.homeowner owns veteran use time) := by
  unfold Clauses Realty.homeowner; split <;> simp_all <;> grind

theorem deed (value debt : Nat) :
    Clauses (value > 10000) (value - debt ≤ 10000)
      0 (55*((value-debt+49999)/50000)) 0 (California.Property.deedTaxCents value debt) := by
  simp only [Clauses, California.Property.deedTaxCents]; split <;> omega


theorem appreciated_share (s : Giving.Shares) :
    Clauses (s.delivered.stamp > (ISO.afterMonths s.acquired 12).stamp ∧ s.value > s.basis)
      (s.electBasis = true) (min s.value s.basis) s.value s.basis (Giving.property s) := by
  unfold Clauses Giving.property Giving.byValue; split <;> simp_all <;> grind

theorem hsa_additional (age : Nat) (a : HSA.Account) :
    let included := a.distribution-a.usedForQualifiedExpenses
    Clauses (included > 0) (a.penaltyExceptionAmount > 0) 0 ((included+2)/5)
      ((included-a.penaltyExceptionAmount+2)/5) (HSA.compute age a).additionalTax := by
  simp [Clauses, HSA.compute]; omega

theorem hsa_later_year (excess : Nat) (lost disabledOrDied : Bool) :
    Clauses (lost = true) (disabledOrDied = true) (0,0)
      ((excess+6)/12,(excess+60)/120) (0,0) (HSA.recapture excess lost disabledOrDied) := by
  cases lost <;> cases disabledOrDied <;> simp [Clauses,HSA.recapture]

theorem wages_apart (married apart separate earned transferred : Bool) (a b : Nat) :
    let equalShares := ((a+b)/2,(a+b)/2)
    Clauses (married = true ∧ apart = true ∧ separate = true ∧ earned = true)
      (transferred = true) equalShares (a,b) equalShares
      (Community.assigned a b (Community.rule66a married apart separate earned transferred)) := by
  unfold Clauses Community.assigned Community.rule66a
  split <;> simp_all [and_assoc] <;> grind

theorem marital_gift (t : Wealth.Donee) (n : Nat) :
    Clauses (t ≠ .nonSpouse) (t = .noncitizenSpouse)
      (n-19000) 0 (n-190000) (Wealth.taxable t n 0) := by
  unfold Clauses
  constructor
  · intro h
    have : t = .nonSpouse := Classical.not_not.mp h
    subst t; exact Nat.add_zero (n-19000)
  constructor
  · intro h k
    cases t <;> first | contradiction | rfl
  · intro _ h
    subst t; rfl

theorem inheritance_basis (old market : Nat) (d : Date) (b : Wealth.DonatedBack) :
    Clauses (b.toDonorOrDonorSpouse = true ∧ b.valueOnGift > b.basisOnGift)
      (b.donated.stamp ≤ d.stamp ∧ d.stamp < (ISO.afterMonths b.donated 12).stamp)
      market market old (Wealth.inherited old market (Wealth.exception1014 d b)).gain := by
  by_cases ex : Wealth.exception1014 d b = true <;>
    simp only [Clauses,Wealth.inherited,ex, ↓reduceIte] <;>
    simp [Wealth.exception1014, and_assoc] at ex <;> grind

/-- State Schedule P versus IRC §55(d)(4)(A)(iii). -/
theorem different_child_limits (x : Personal.Input) (p : Personal.Prepared) (it : Bool)
    (caAMTI : Int) (earned : Nat) :
    let u := Personal.federal x p it
    let f := (TaxCode.Individual.withScheduleCQbi p.h).filing
    u.audit.exemptionSixteenths =
      TaxCode.Individual.C.exemptionQ f (TaxCode.Individual.C.amtiQ f u.audit.rawAMTI) ∧
    California.amtExemption f caAMTI (some earned) =
      min (California.amtExemption f caAMTI none) (9750+earned) := by
  exact ⟨rfl,rfl⟩

theorem business_preference (s : California.BusinessAMT) :
    Clauses (s.grossReceipts < 1000000) (s.taxableBusinessIncome < 0)
      s.businessAdjustments (-s.taxableBusinessIncome) 0 (California.businessAMT s) := by
  unfold Clauses California.businessAMT California.pos; split <;> omega

theorem care_cap (c : California.Care) (f : TaxCode.Individual.Filing) (agi : Int) (h : agi > 100000) :
    California.careCredit c f agi = 0 := by simp [California.careCredit,h]

theorem senior_head (age : Nat) (agi taxable : Int) (history : Bool) :
    Clauses (history = true ∧ age ≥ 65) (agi > 98652) 0
      (min 1860 (California.percent taxable 2)) 0 (California.seniorHead age agi taxable history) := by
  unfold Clauses California.seniorHead; split <;> simp_all <;> grind

theorem resident_rent (f : TaxCode.Individual.Filing) (agi : Int) :
    Clauses (agi ≤ if California.narrow f then 53994 else 107988) (California.narrow f = true)
      0 120 60 (California.renter f agi .ordinary) := by
  cases f <;> simp [Clauses, California.renter, California.narrow] <;> omega

theorem foreign_state_cap (o : California.OtherState) (tax agi : Int) :
    let a := California.portion tax (California.share o.doubleTaxedHere agi)
    let b := California.portion o.taxPaidThere (California.share o.doubleTaxedThere o.otherAGI)
    California.otherStateCredit o tax agi ≤ a ∧ California.otherStateCredit o tax agi ≤ b := by
  unfold California.otherStateCredit; dsimp only; omega

theorem tangible_shipments (government delivered here destinationTaxable : Bool) :
    Clauses (government = true) (here = false) (delivered || (here && !destinationTaxable))
      true false (California.Enterprise.tangibleSaleHere government delivered here destinationTaxable) := by
  cases government <;> cases here <;> simp [Clauses,California.Enterprise.tangibleSaleHere]

theorem sale_factor (income : Int) (f : California.Enterprise.Factor) :
    (California.Enterprise.singleSales income f).isSome = true ↔ 0 < f.total ∧ f.here ≤ f.total := by
  unfold California.Enterprise.singleSales; split <;> simp_all <;> omega

theorem ace_downside (base ace : Int) (prior : Nat) (down : ace < base) :
    -(prior : Int) ≤ California.Enterprise.aceAdjustment base ace prior := by
  simp only [California.Enterprise.aceAdjustment, Int.not_le.mpr down, ↓reduceIte]; omega

theorem nominal_business_limit (c : California.Enterprise.Corporation) :
    (California.Enterprise.corporate c).credits ≤
      5000000 + (c.priorAMT : Int) + c.uncappedBelowTMT := by
  simp only [California.Enterprise.corporate]; omega

theorem child_support (n : Nat) (p : Kin.Candidate) (won : Bool) (regular : p.release = none) :
    Clauses (Kin.shared n p = true ∧ won = true) (2*p.ownSupport > p.totalSupport)
      false true false (Kin.assess n p won).child := by
  simp [Clauses,Kin.assess,regular]; grind

theorem child_identifier (n : Nat) (p : Kin.Candidate) (won : Bool) :
    let q := Kin.assess n p won
    let base := Kin.shared n p = true ∧ won = true
    Clauses base (p.idTimely = .itin ∨ p.idTimely = .atin ∨ p.idTimely = .benefitsSSN) false true false q.usEarnedChild ∧
    Clauses base (p.livedTogetherCA ≤ 182 ∨ p.idTimely = .atin) false true false q.caEarnedChild := by
  cases id : p.idTimely <;> simp [Kin.assess,Kin.Identification.works32,Kin.Identification.accepted3514,Clauses,id] <;> grind

theorem competing_parents (m n : Nat) (a b : Int) :
    Clauses (m = n) (a = b) (some (decide (m > n))) (some (decide (a > b))) none
      (Kin.priority true a (.parentAgainstParent m n b)) := by
  unfold Clauses Kin.priority Kin.prefer; simp; grind

theorem wash_purchase (dealer ordinary : Bool) (sold : Date) (p : Trade.Purchase) :
    Clauses (p.substantiallyIdentical = true ∧ Trade.inWindow sold p.onDate = true)
      (dealer = true ∧ ordinary = true) false true false (Trade.eligible dealer ordinary sold p) := by
  simp [Clauses,Trade.eligible]; grind

theorem wash_basis (n loss : Nat) (p : Trade.Purchase) :
    Clauses (n > 0) (p.inOwnIra = true) none (some (n*p.costPerShareCents + n*loss))
      none (Trade.allocate n loss p).matchingTaxableBasisCents := by
  unfold Clauses Trade.allocate; dsimp; split <;> simp_all <;> grind

/-- The amount changes on *issuance* after the date of enactment.
    Do not substitute a calendar-year or a taxpayer acquisition test. -/
theorem issue_gate (issued : Date) (ok : issued.valid = true) :
    QSBS.assetsLimit issued =
      if Time.testAt ⟨.stock,.after,⟨2025,7,4⟩⟩ .stock issued = some true
      then 75000000 else 50000000 := by
  have h : (California.Date.mk 2025 7 4).valid = true := by decide +kernel
  have k : (California.Date.mk 2025 7 4).stamp = 20250704 := rfl
  simp [Time.testAt,Time.succeeds,QSBS.assetsLimit,h,k,ok]; split <;> split <;> omega

theorem nominal_ctc (id : Bool) (kids other : Nat) :
    let credit := TaxCode.Individual.D.ctcTentative (TaxCode.Individual.D.ctcCounts id kids 0 other)
    Clauses (0 < kids) (id = false) (500*(other : Int))
      (2200*(kids : Int) + 500*(other : Int)) (500*((kids : Int)+other)) credit := by
  cases id <;> simp [Clauses,TaxCode.Individual.D.ctcCounts,TaxCode.Individual.D.ctcTentative,
    TaxCode.Individual.D.ctcPerChild,TaxCode.Individual.D.odcPerDependent] <;> omega

theorem source_wages (p : OptionSource.Facts) (day : Date) (wage : Nat)
    (valid : p.grantToExercise.total > 0) :
    Clauses (OptionSource.inside p day = false) (p.grantToExercise.here = 0)
      (wage : Int) (California.nearest (wage*p.grantToExercise.here : Nat) p.grantToExercise.total)
      0 (OptionSource.earned p day wage) := by
  cases h : OptionSource.inside p day <;> simp [Clauses,OptionSource.earned,h]
  intro zero
  simp [zero,California.nearest]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem maintenance (a : Alimony.Instrument) (ca : Bool) (p : Alimony.Payment) :
    Clauses (Alimony.eligible a.document p = true) (Alimony.old a ca p.day = false)
      0 (Alimony.spousal p) 0 (Alimony.taxable a ca p) := by
  cases h : Alimony.eligible a.document p <;> cases i : Alimony.old a ca p.day <;>
    simp [Clauses,Alimony.taxable,h,i]

theorem front_loading (s : Alimony.Support) (ca : Bool) :
    Clauses (Alimony.firstYear s ca = 2023) (s.ceasedOnDeathOrPayeeRemarriage = true)
      0 (Alimony.excess (Alimony.total s ca true 2023) (Alimony.total s ca true 2024) (Alimony.total s ca true 2025)) 0
      (Alimony.recapture s ca) := by
  unfold Clauses Alimony.recapture
  grind

theorem holding_test (x : Retained.Facts) :
    Clauses (5*x.holdingIncome ≥ 3*x.adjustedOrdinaryGross ∧ 2*x.maxFiveValue > x.outstandingThen)
      (Retained.excepted x.category) false true false (Retained.holding x) := by
  unfold Clauses Retained.holding Retained.thresholds
  grind

theorem accumulation (phc exempt passiveForeign avoids : Bool) :
    Clauses (avoids = true) (phc || exempt || passiveForeign)
      false true false (decide (Retained.classify phc exempt passiveForeign avoids = .accumulated)) := by
  cases phc <;> cases exempt <;> cases passiveForeign <;> cases avoids <;> simp [Clauses,Retained.classify]

end TaxLaw.Rules

