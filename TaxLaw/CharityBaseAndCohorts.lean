import TaxLaw.CharitableFloorsAndHighBrackets

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity
open TaxCode.Individual (Filing)

structure YearOfCharity where
  year : Nat
  filing : Filing
  corporation : Bool
  gift : Gift
  contributionBaseNoLossCarryback : Nat
  qualifiedCurrentAmountsByLimit : Groups
  basisElection : Bool
  farmGross : Nat
  allGross : Nat
  farmlandAvailable : Bool
  requiredToRemainAvailable : Bool
  basisAdjustedForFormerContributions : Bool
  accrualBoardAndReturnElection : Bool
  futureTangibleOrFixture : Bool
  interveningRightsExpired : Bool
  remainingRightsHeldByUnrelated : Bool
  operatingFoundation : Bool
  allCorpusDistributedTimelyWithProof : Bool
  pooled509Rights : Bool
  fundedAnnualPayoutMade : Bool
  timelyCorpusDistribution : Bool
  nonitemizer : Bool
  supports509a3 : Bool
  allQualifiedCurrentCashExcludingAdvisedAnd509a3 : Nat
  carryFrom : Vintage
  previouslyUsed : Nat
  earlierClassAInYear : Nat
  lossOffsetOnExcess : Nat
  deriving Repr,ToJson,FromJson

/-- For 2026, §170(b)(1)(B)(ii) reduces the cash charged against
    the residual room by at most 10% of the base. Apply (G)(iii) to
    the (A) ceiling and compute (B)(ii)(I) before the (C) cap. -/
def percentage26 (base : Nat) (q : Groups) : Groups :=
  let half := pct base 5
  let t := pct base 3
  let g := min q.cash (pct base 6)
  let ac := min (half-g) (q.usual+q.capital)
  let room := min t (half-(ac+(g-pct base 1)))
  let a := min q.usual (half-g)
  let b := min q.other room
  let c := min (ac-a) t
  let d := min q.privateGain (min (pct base 2) (min (room-b) (t-c)))
  let total := g+a+b+c+d
  let e := min q.conservation (half-total)
  ⟨g,a,b,c,d,e,min q.ranch (base-total-e)⟩

theorem cash_coordination26 (base : Nat) (g : Groups) :
    let z := percentage26 base g
    z.usual+z.capital ≤ pct base 5 - z.cash ∧
    z.cash+z.usual+z.capital ≤ pct base 6 ∧
    z.capital+z.privateGain ≤ pct base 3 := by
  have h : pct base 5 ≤ pct base 6 := by unfold pct; omega
  simp only [percentage26]
  omega

def currentPercentages (x : YearOfCharity) :=
  let b := x.contributionBaseNoLossCarryback
  let g := x.qualifiedCurrentAmountsByLimit
  if x.year≥2026 then percentage26 b g else worksheet b g

def lostToFloor (x : YearOfCharity) := floor170 x.year x.contributionBaseNoLossCarryback (currentPercentages x)
def excess170 (x : YearOfCharity) :=
  let excess := difference x.qualifiedCurrentAmountsByLimit (currentPercentages x)
  add (scaledGifts excess) (floorCarry (amount excess>0) (lostToFloor x))

def classF170 (x : YearOfCharity) := foundation x.operatingFoundation x.allCorpusDistributedTimelyWithProof
  x.pooled509Rights x.fundedAnnualPayoutMade x.timelyCorpusDistribution
def recognizedNow (x : YearOfCharity) :=
  let d := x.gift.date
  let extended := x.corporation && x.accrualBoardAndReturnElection &&
    d.year==x.year+1 && d.month*100+d.day≤415
  d.valid && (d.year==x.year || extended) &&
    futurePossession x.futureTangibleOrFixture x.interveningRightsExpired x.remainingRightsHeldByUnrelated

def fractionLine (ok : Bool) (n k : Nat) : EstimateLine := [clause ok False (.fractionalDollars n k)]

def inYearOfDonation (x : YearOfCharity) : List EstimateLine :=
  let g := x.gift
  let validDate := recognizedNow x
  let corp := x.corporation
  let election := corp && x.accrualBoardAndReturnElection
  let verified := g.otherPrerequisitesVerified && recordsSufficient false corp g
  [baseLine (validDate && verified) (value false corp x.basisElection g) ++
     missingEstimate (!g.otherPrerequisitesVerified) "Verify eligibility, deductions and return evidence",
   taxLine election "Accrual corporate election",taxLine election "Board approval during year",
   quarterDate (election && g.date.year==x.year+1) ⟨x.year+1,4,15⟩,
   numbers (election && validDate) x.year,
   taxUnless x.futureTangibleOrFixture (!(x.interveningRightsExpired || x.remainingRightsHeldByUnrelated))
     "Treat future interest as paid"]

def yearGroupsSupported (x : YearOfCharity) :=
  (x.year==2025 || x.year==2026) && !x.corporation && !x.nonitemizer &&
  (x.gift.group != .foundationF || classF170 x) &&
  (x.qualifiedCurrentAmountsByLimit.ranch == 0 ||
   (farmer x.farmGross x.allGross && (!x.farmlandAvailable || x.requiredToRemainAvailable))) &&
  (!x.basisElection || (x.basisAdjustedForFormerContributions && x.qualifiedCurrentAmountsByLimit.capital==0))

def individualGiftBases (x : YearOfCharity) : List EstimateLine :=
  let g := x.gift
  let ok := yearGroupsSupported x
  let large := major false g.forUse g.group && donee false false g.recipient
  let test := fun k => taxLine (ok && large && g.group==k) "Recipient within section 170(b)(1)(A)"
  let b := x.contributionBaseNoLossCarryback
  let cur := x.qualifiedCurrentAmountsByLimit
  let a := currentPercentages x
  let over := difference cur a
  let f := lostToFloor x
  let newLaw := ok && x.year==2026
  let room := pct b 5-a.cash
  let offsetCash := min (pct b 1) a.cash
  let baseUse := min room (cur.usual+cur.capital)+a.cash
  let ranch := farmer x.farmGross x.allGross
  let increased := ranch && (!x.farmlandAvailable || x.requiredToRemainAvailable)
  let foundationGift := ok && g.group==.foundationF
  let full := baseLine ok
  let removed := fun n => fractionLine newLaw n 200
  [fractionLine ok (200*amount a-amount f) 200 ++
     missingEstimate (!x.corporation && !x.nonitemizer && !ok) "Verify year, elections and foundation status",
   taxLine (ok && large) "Eligible organization",test .church,test .educational,test .medical,
   test .publicCollegeSupport,test .governmental,test .publiclySupported,test .foundationF,
   test .public509,test .agriculturalResearchOnly,test .charteredVeterans,full (a.usual+a.capital),
   full (a.other+a.privateGain), full (pct b 3),
   full (pct b 5 - (baseUse-(if newLaw then offsetCash else 0))),full baseUse,baseLine newLaw offsetCash,
   full over.other,full a.capital,full over.capital,
   taxLine (ok && x.basisElection) "Reduce all elected gains and revalue earlier carries",
   taxLine (ok && appreciated false g.date g.item) "Capital gain property",
   full a.privateGain,full (pct b 2),full (pct b 3 - a.capital),
   taxLine ok "Take private capital property after other gifts",full over.privateGain,
   full a.conservation,full (over.conservation+over.ranch),
   taxLine ok "Account for conservation outside A through D",
   baseLine (ok && increased) a.ranch,taxUnless (ok && ranch && x.farmlandAvailable) (!x.requiredToRemainAvailable)
     "Production property remains available",taxLine (ok && ranch) "More than half of gross from farming",
   taxLine (foundationGift && classF170 x) "Qualifying private foundation",
   taxLine (foundationGift && x.operatingFoundation) "Operating foundation",
   taxLine (foundationGift && x.allCorpusDistributedTimelyWithProof) "Full timely qualifying distributions from corpus",
   taxLine (foundationGift && x.pooled509Rights && x.fundedAnnualPayoutMade && x.timelyCorpusDistribution)
     "Qualifying pooled foundation",
   full a.cash,full (pct b 6),baseLine newLaw (a.usual+a.capital),full over.cash,
   taxLine ok "Cash under G outside A",full room,full b,removed (amount f),
   removed f.privateGain,removed f.capital,removed f.other,removed (f.conservation+f.ranch),removed f.usual,removed f.cash]

def individualCarry (x : YearOfCharity) : List EstimateLine :=
  let ok := yearGroupsSupported x
  let base := x.contributionBaseNoLossCarryback
  let room := pct base 5 - x.earlierClassAInYear - x.qualifiedCurrentAmountsByLimit.usual -
    (currentPercentages x).cash - (currentPercentages x).capital
  let year := x.carryFrom.year
  let openCarry := ok && year<x.year && x.year≤year+5
  let remaining := x.carryFrom.balance.usual-x.previouslyUsed
  let over := excess170 x
  let extra := amount over-amount (scaledGifts (difference x.qualifiedCurrentAmountsByLimit (currentPercentages x)))
  let after := fun n => fractionLine ok n 200
  [baseLine openCarry (min room remaining),baseLine openCarry room,baseLine openCarry remaining,
   after (amount over - 200*x.lossOffsetOnExcess),
   fractionLine (ok && x.year==2026) extra 200,taxLine ok "Apply each carry period before NOL use",
   after over.usual,after (over.capital+over.privateGain+over.conservation+over.ranch+over.cash),
   after over.other,after (amount (lostToFloor x))]

def ordinaryGiftFacts (year dollars : Nat) : YearOfCharity :=
  ⟨year,.single,false,{sampleGift 1 (.cash dollars) with date:=⟨year,4,1⟩},
   100000,{cash:=dollars},false,0,100000,false,false,true,false,false,true,true,
   false,false,false,false,false,false,false,dollars,⟨year-1,{}⟩,0,0,0⟩

theorem extra_dollar_carries_floor :
    amount (excess170 (ordinaryGiftFacts 2026 60000)) = 0 ∧
    amount (excess170 (ordinaryGiftFacts 2026 60001)) = 501*200 ∧
    amount (excess170 (ordinaryGiftFacts 2025 60001)) = 200 := by decide

end TaxLaw.IncomeDeductionsLaw
