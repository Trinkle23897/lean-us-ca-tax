import TaxLaw.DonationChapter

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ContributionTask where
  | stateElection449 (facts : ChoiceFacts)
  | stateElection448 (facts : ChoiceFacts)
  | stateElection438 (facts : ChoiceFacts)
  | stateElection403 (facts : ChoiceFacts)
  | stateElection424 (facts : ChoiceFacts)
  | stateElection439 (facts : ChoiceFacts)
  | stateElection401 (facts : ChoiceFacts)
  | stateElection400 (facts : ChoiceFacts)
  | stateElection405 (facts : ChoiceFacts)
  | stateElection406 (facts : ChoiceFacts)
  | stateElection408 (facts : ChoiceFacts)
  | stateElection407 (facts : ChoiceFacts)
  | stateElection445 (facts : ChoiceFacts)
  | stateElection413 (facts : ChoiceFacts)
  | stateElection447 (facts : ChoiceFacts)
  | stateElection422 (facts : ChoiceFacts)
  | stateElection423 (facts : ChoiceFacts)
  | stateElection431 (facts : ChoiceFacts)
  | stateAccount449 (facts : GrantFacts)
  | stateAccount448 (facts : GrantFacts)
  | stateAccount438 (facts : GrantFacts)
  | stateAccount403 (facts : GrantFacts)
  | stateAccount424 (facts : GrantFacts)
  | stateAccount439 (facts : GrantFacts)
  | stateAccount401 (facts : GrantFacts)
  | stateAccount400 (facts : GrantFacts)
  | stateAccount405 (facts : GrantFacts)
  | stateAccount406 (facts : GrantFacts)
  | stateAccount408 (facts : GrantFacts)
  | stateAccount407 (facts : GrantFacts)
  | stateAccount445 (facts : GrantFacts)
  | stateAccount413 (facts : GrantFacts)
  | stateAccount447 (facts : GrantFacts)
  | stateAccount422 (facts : GrantFacts)
  | stateAccount423 (facts : GrantFacts)
  | stateAccount431 (facts : GrantFacts)
  | stateProgram449 (facts : GrantFacts)
  | stateProgram448 (facts : GrantFacts)
  | stateProgram438 (facts : GrantFacts)
  | stateProgram424 (facts : GrantFacts)
  | stateProgram439 (facts : GrantFacts)
  | stateProgram401 (facts : GrantFacts)
  | stateProgram405 (facts : GrantFacts)
  | stateProgram406 (facts : GrantFacts)
  | stateProgram408 (facts : GrantFacts)
  | stateProgram407 (facts : GrantFacts)
  | stateProgram445 (facts : GrantFacts)
  | stateProgram413 (facts : GrantFacts)
  | stateProgram447 (facts : GrantFacts)
  | stateProgram422 (facts : GrantFacts)
  | stateProgram423 (facts : GrantFacts)
  | stateProgram431 (facts : GrantFacts)
  | stateExpires449 (facts : TestYear)
  | stateExpires448 (facts : TestYear)
  | stateExpires438 (facts : TestYear)
  | stateExpires403 (facts : TestYear)
  | stateExpires424 (facts : TestYear)
  | stateExpires439 (facts : TestYear)
  | stateExpires401 (facts : TestYear)
  | stateExpires405 (facts : TestYear)
  | stateExpires406 (facts : TestYear)
  | stateExpires408 (facts : TestYear)
  | stateExpires407 (facts : TestYear)
  | stateExpires445 (facts : TestYear)
  | stateExpires413 (facts : TestYear)
  | stateExpires447 (facts : TestYear)
  | stateExpires422 (facts : TestYear)
  | stateExpires423 (facts : TestYear)
  | stateExpires431 (facts : TestYear)
  | fund18743 (facts : GrantFacts)
  | fund18761 (facts : GrantFacts)
  | fund18762 (facts : GrantFacts)
  | fund18773 (facts : GrantFacts)
  | fund18791 (facts : GrantFacts)
  | fund18792 (facts : GrantFacts)
  | fund18854 (facts : GrantFacts)
  | fund18871 (facts : ChapterElection)
  | fund18872 (facts : GrantFacts)
  | fund18873 (facts : ChapterElection)
  | fund18874 (facts : ChapterElection)
  | fund18881 (facts : GrantFacts)
  | ballot6096 (facts : FederalBallot)
  deriving Repr, ToJson, FromJson

def contributionsPlan : ContributionTask → Plan Effect
  | .stateElection449 x => ⟨"18700",giftRows .parkinson x⟩
  | .stateElection448 x => ⟨"18720",giftRows .pediatric x⟩
  | .stateElection438 x => ⟨"18730",giftRows .advocacy x⟩
  | .stateElection403 x => ⟨"18741",giftRows .endangered x⟩
  | .stateElection424 x => ⟨"18745",giftRows .coast x⟩
  | .stateElection439 x => ⟨"18749",giftRows .wildlife x⟩
  | .stateElection401 x => ⟨"18763",giftRows .dementia x⟩
  | .stateElection400 x => ⟨"18771",giftRows .seniors x⟩
  | .stateElection405 x => ⟨"18793",giftRows .breast x⟩
  | .stateElection406 x => ⟨"18801",giftRows .firefighters x⟩
  | .stateElection408 x => ⟨"18805",giftRows .officers x⟩
  | .stateElection407 x => ⟨"18851",giftRows .food x⟩
  | .stateElection445 x => ⟨"18857",giftRows .mental x⟩
  | .stateElection413 x => ⟨"18861",giftRows .cancer x⟩
  | .stateElection447 x => ⟨"18882",giftRows .als x⟩
  | .stateElection422 x => ⟨"18895",giftRows .supplies x⟩
  | .stateElection423 x => ⟨"18900.1",giftRows .parks x⟩
  | .stateElection431 x => ⟨"18901.9",giftRows .animals x⟩
  | .stateAccount449 x => ⟨"18701",creationRows .parkinson x⟩
  | .stateAccount448 x => ⟨"18721",creationRows .pediatric x⟩
  | .stateAccount438 x => ⟨"18731",creationRows .advocacy x⟩
  | .stateAccount403 x => ⟨"18742",creationRows .endangered x⟩
  | .stateAccount424 x => ⟨"18746",creationRows .coast x⟩
  | .stateAccount439 x => ⟨"18749.1",creationRows .wildlife x⟩
  | .stateAccount401 x => ⟨"18764",creationRows .dementia x⟩
  | .stateAccount400 x => ⟨"18772",creationRows .seniors x⟩
  | .stateAccount405 x => ⟨"18794",creationRows .breast x⟩
  | .stateAccount406 x => ⟨"18802",creationRows .firefighters x⟩
  | .stateAccount408 x => ⟨"18806",creationRows .officers x⟩
  | .stateAccount407 x => ⟨"18852",creationRows .food x⟩
  | .stateAccount445 x => ⟨"18857.1",creationRows .mental x⟩
  | .stateAccount413 x => ⟨"18862",creationRows .cancer x⟩
  | .stateAccount447 x => ⟨"18883",creationRows .als x⟩
  | .stateAccount422 x => ⟨"18896",creationRows .supplies x⟩
  | .stateAccount423 x => ⟨"18900.2",creationRows .parks x⟩
  | .stateAccount431 x => ⟨"18901.9.1",creationRows .animals x⟩
  | .stateProgram449 x => ⟨"18702",grantRows .parkinson x⟩
  | .stateProgram448 x => ⟨"18722",grantRows .pediatric x⟩
  | .stateProgram438 x => ⟨"18732",grantRows .advocacy x⟩
  | .stateProgram424 x => ⟨"18747",grantRows .coast x⟩
  | .stateProgram439 x => ⟨"18749.2",grantRows .wildlife x⟩
  | .stateProgram401 x => ⟨"18765",grantRows .dementia x⟩
  | .stateProgram405 x => ⟨"18795",grantRows .breast x⟩
  | .stateProgram406 x => ⟨"18803",grantRows .firefighters x⟩
  | .stateProgram408 x => ⟨"18807",grantRows .officers x⟩
  | .stateProgram407 x => ⟨"18853",grantRows .food x⟩
  | .stateProgram445 x => ⟨"18857.2",grantRows .mental x⟩
  | .stateProgram413 x => ⟨"18863",grantRows .cancer x⟩
  | .stateProgram447 x => ⟨"18884",grantRows .als x⟩
  | .stateProgram422 x => ⟨"18897",grantRows .supplies x⟩
  | .stateProgram423 x => ⟨"18900.3",grantRows .parks x⟩
  | .stateProgram431 x => ⟨"18901.9.2",grantRows .animals x⟩
  | .stateExpires449 x => ⟨"18703",sunsetRows .parkinson x⟩
  | .stateExpires448 x => ⟨"18723",sunsetRows .pediatric x⟩
  | .stateExpires438 x => ⟨"18733",sunsetRows .advocacy x⟩
  | .stateExpires403 x => ⟨"18744",sunsetRows .endangered x⟩
  | .stateExpires424 x => ⟨"18748",sunsetRows .coast x⟩
  | .stateExpires439 x => ⟨"18749.3",sunsetRows .wildlife x⟩
  | .stateExpires401 x => ⟨"18766",sunsetRows .dementia x⟩
  | .stateExpires405 x => ⟨"18796",sunsetRows .breast x⟩
  | .stateExpires406 x => ⟨"18804",sunsetRows .firefighters x⟩
  | .stateExpires408 x => ⟨"18808",sunsetRows .officers x⟩
  | .stateExpires407 x => ⟨"18855",sunsetRows .food x⟩
  | .stateExpires445 x => ⟨"18857.3",sunsetRows .mental x⟩
  | .stateExpires413 x => ⟨"18864",sunsetRows .cancer x⟩
  | .stateExpires447 x => ⟨"18885",sunsetRows .als x⟩
  | .stateExpires422 x => ⟨"18898",sunsetRows .supplies x⟩
  | .stateExpires423 x => ⟨"18900.4",sunsetRows .parks x⟩
  | .stateExpires431 x => ⟨"18901.9.3",sunsetRows .animals x⟩
  | .fund18743 x => ⟨"18743",policyRows 18743 x⟩
  | .fund18761 x => ⟨"18761",policyRows 18761 x⟩
  | .fund18762 x => ⟨"18762",policyRows 18762 x⟩
  | .fund18773 x => ⟨"18773",policyRows 18773 x⟩
  | .fund18791 x => ⟨"18791",policyRows 18791 x⟩
  | .fund18792 x => ⟨"18792",policyRows 18792 x⟩
  | .fund18854 x => ⟨"18854",policyRows 18854 x⟩
  | .fund18871 x => ⟨"18871",chapterRows x⟩
  | .fund18872 x => ⟨"18872",policyRows 18872 x⟩
  | .fund18873 x => ⟨"18873",chapterDefaultRows x⟩
  | .fund18874 x => ⟨"18874",grandfatherRows x⟩
  | .fund18881 x => ⟨"18881",policyRows 18881 x⟩
  | .ballot6096 x => ⟨"US:6096",campaignRows x⟩

def voluntaryGiftsRule := readPlan contributionsPlan
theorem voluntaryGifts_cases (k : String) (x : ContributionTask) (v : Judgments Effect) :
    resolve (voluntaryGiftsRule k) x = some v ↔ permits (voluntaryGiftsRule k) x v :=
  prescribed_effect _ _ _

def giftBalanceRule (k : String) (x : GiftYear) : Option (Resolution FundBalances) := do
  guard (["18871", "18900.1", "18749", "18771", "US:6096"].contains k)
  let b ← checkBothForms x
  return .onlyWhen true b b
theorem giftBalance_cases (k : String) (x : GiftYear) (v : FundBalances) :
    resolve (giftBalanceRule k) x = some v ↔ permits (giftBalanceRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.IncomeDeductionsLaw
