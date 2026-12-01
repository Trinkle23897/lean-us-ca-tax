import TaxLaw.ReviewCorporateAnnualGrossReceipts
import TaxLaw.ReviewCorporateBankPayment
import TaxLaw.ReviewCorporateBeverageAdministration
import TaxLaw.ReviewCorporateBeverageCredits
import TaxLaw.ReviewCorporateBeverageVolume
import TaxLaw.ReviewCorporateChildElection
import TaxLaw.ReviewCorporateContributionLevels
import TaxLaw.ReviewCorporateDrugAgreement
import TaxLaw.ReviewCorporateEmploymentDeposit
import TaxLaw.ReviewCorporateExciseDefinitions
import TaxLaw.ReviewCorporateFacilityFailures
import TaxLaw.ReviewCorporateForeignNotice
import TaxLaw.ReviewCorporateImportedRates
import TaxLaw.ReviewCorporateListedPositions
import TaxLaw.ReviewCorporateOverpaymentDates
import TaxLaw.ReviewCorporatePenaltyClaim
import TaxLaw.ReviewCorporatePreparerDisclosure
import TaxLaw.ReviewCorporateReportingErrors
import TaxLaw.ReviewCorporateRoundedShortRate
import TaxLaw.ReviewCorporateSalePrices
import TaxLaw.ReviewCorporateSolicitationDays
import TaxLaw.ReviewCorporateStateAwards
import TaxLaw.ReviewCorporateStateEvents
import TaxLaw.ReviewCorporateSupplierPenalty
import TaxLaw.ReviewCorporateZoneInvestments
import TaxLaw.ReviewCorporateZoneReporting
import TaxLaw.ReviewFederalAdministration
import TaxLaw.ReviewFederalAgencies
import TaxLaw.ReviewFederalAssessments
import TaxLaw.ReviewFederalBasics
import TaxLaw.ReviewFederalChildAdvance
import TaxLaw.ReviewFederalConcessions
import TaxLaw.ReviewFederalCourt
import TaxLaw.ReviewFederalEvidence
import TaxLaw.ReviewFederalFunds
import TaxLaw.ReviewFederalHealthReports
import TaxLaw.ReviewFederalInversionTransfers
import TaxLaw.ReviewFederalInversions
import TaxLaw.ReviewFederalMiners
import TaxLaw.ReviewFederalOfficials
import TaxLaw.ReviewFederalOrdering
import TaxLaw.ReviewFederalOversight
import TaxLaw.ReviewFederalPensions
import TaxLaw.ReviewFederalPharmacy
import TaxLaw.ReviewFederalPolicies
import TaxLaw.ReviewFederalPublicMoney
import TaxLaw.ReviewFederalQpa
import TaxLaw.ReviewFederalRemedies
import TaxLaw.ReviewFederalReprisal
import TaxLaw.ReviewFederalTrustEstimates
import TaxLaw.ReviewFederalWorkers
import TaxLaw.ReviewIncomeCalifornia
import TaxLaw.ReviewIncomeCollection
import TaxLaw.ReviewIncomeContributions
import TaxLaw.ReviewIncomeCredits
import TaxLaw.ReviewIncomeFoundations
import TaxLaw.ReviewIncomeHealth
import TaxLaw.ReviewIncomeOrganizations
import TaxLaw.ReviewIncomePartnership
import TaxLaw.ReviewIncomeProperty
import TaxLaw.ReviewIncomeReporting
import TaxLaw.ReviewIncomeTrust
import TaxLaw.ReviewIncomeValuation
import TaxLaw.ReviewMitigationSale
import TaxLaw.ReviewNavigation
import TaxLaw.ReviewProcedureAir
import TaxLaw.ReviewProcedureAnnualClaims
import TaxLaw.ReviewProcedureAnnualLimits
import TaxLaw.ReviewProcedureAppeal
import TaxLaw.ReviewProcedureAssessment
import TaxLaw.ReviewProcedureCampus
import TaxLaw.ReviewProcedureCommon
import TaxLaw.ReviewProcedureDuration
import TaxLaw.ReviewProcedureFinality
import TaxLaw.ReviewProcedureForeignStock
import TaxLaw.ReviewProcedureFoundation
import TaxLaw.ReviewProcedureFranchiseLien
import TaxLaw.ReviewProcedureGroupCoverage
import TaxLaw.ReviewProcedureHarbor
import TaxLaw.ReviewProcedureHealthCorrection
import TaxLaw.ReviewProcedureHearing
import TaxLaw.ReviewProcedureHighway
import TaxLaw.ReviewProcedureIndividualProtection
import TaxLaw.ReviewProcedureInterest
import TaxLaw.ReviewProcedureLegalization
import TaxLaw.ReviewProcedureLien
import TaxLaw.ReviewProcedureNotice
import TaxLaw.ReviewProcedurePayroll
import TaxLaw.ReviewProcedurePlanFee
import TaxLaw.ReviewProcedurePlanFunding
import TaxLaw.ReviewProcedureReferences
import TaxLaw.ReviewProcedureReversion
import TaxLaw.ReviewProcedureService
import TaxLaw.ReviewProcedureSpecialFees
import TaxLaw.ReviewProcedureTrustExcises
import TaxLaw.ReviewProcedureVehicleSales
import TaxLaw.ReviewProcedureWarrant
import TaxLaw.ReviewSite

namespace TaxLaw.ReviewCatalogue
open ReviewEvidence

def «CA:10753.2@RTC10753.2.200421132#3.0» : Site where
  address := ⟨"CA:10753.2@RTC10753.2.200421132", 3, 0⟩
  digest := "a9149bd8480d5bf6bf3e90ff68b3d4cce0b7e0672d9bbfd66526536e9fe758b7"
  locator := "CA:10753.2@RTC10753.2.200421132/3"
  words := "(d) Notwithstanding any other provision of law, this section is operative for the period beginning on and after the effective date of the act amending this subdivision."
  message := "Verify effective date of class schedule"
  sample := "credits-ca-10753-2"
  replay := 13943
  basis := "Stats. 2004 ch. 211 §32 的生效日为 2004-08-05。按登记日期、车辆类型和年次衔接普通估值或 §10753.3。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=10753.2.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=10753.3.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=VEH&sectionNum=5014.1."]
  lemma := "TaxLaw.ReviewProcedure.vehicle_start_and_coach"
  rule := TaxLaw.ReviewProcedure.classRule

def «CA:11502@RTC11502.1996872148#0.3» : Site where
  address := ⟨"CA:11502@RTC11502.1996872148", 0, 3⟩
  digest := "65015021462cc267bdabd9cd43d2e80d77f5643b8f0223be6c8fce692baedeb2"
  locator := "CA:11502@RTC11502.1996872148/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-11502"
  replay := 16979
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11502."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:11534@RTC11534.20107218#0.2» : Site where
  address := ⟨"CA:11534@RTC11534.20107218", 0, 2⟩
  digest := "46d0c95d575cd98e57758ec6e0e4c0c9d3a92a71a41d1efd87ae3dd0c7d88868"
  locator := "CA:11534@RTC11534.20107218/0"
  words := "(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount equal to the board’s costs for collection, as reasonably determined by the board. The collection cost recovery fee shall be imposed only if the board has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee."
  message := "Revise the proposed fee to comply with the statutory cost rule."
  sample := "procedure-ca-11534"
  replay := 16674
  basis := "铁路征管费应等于合理成本。原提议偏低，按差额改正并适用书面预警和合理理由减免。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11534."]
  lemma := "TaxLaw.ReviewProcedure.equal_cost_even_when_proposed_lower"
  rule := TaxLaw.ReviewProcedure.railFeeRule

def «CA:11555@RTC11555.1996108741#0.8» : Site where
  address := ⟨"CA:11555@RTC11555.1996108741", 0, 8⟩
  digest := "0df649c7f9d9cb3d08fbd292151f4f610c1eba69d3021e4328865bac3fdba5c7"
  locator := "CA:11555@RTC11555.1996108741/0"
  words := "Interest shall be paid upon the amount of any overpayment of tax at the adjusted annual rate established pursuant to Section 19521 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the overpayment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board from the first day of the month following the month the tax becomes due. The interest shall be paid:"
  message := "Check intervening adjusted annual rates and whether §19521(b) compounding applies."
  sample := "procedure-ca-11555"
  replay := 17501
  basis := "私人铁路车退税按多段年利率分别计算单利和日复利。原例两者相差一美分，§19521(b) 是否连同计算方法纳入须另核。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11555.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19521.", "https://www.ftb.ca.gov/pay/penalties-and-interest/interest-and-estimate-penalty-rates.html"]
  lemma := "TaxLaw.ReviewProcedure.same_rates_different_methods"
  rule := TaxLaw.ReviewProcedure.railRule

def «CA:11657@RTC11657.2000105221.7#3.1» : Site where
  address := ⟨"CA:11657@RTC11657.2000105221.7", 3, 1⟩
  digest := "d7dc318d0d1b155accf4dafb16956f0bad87cf78cc244e0866b791e56e28076f"
  locator := "CA:11657@RTC11657.2000105221.7/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-11657"
  replay := 16808
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11657."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:11657@RTC11657.2000105221.7#6.1» : Site where
  address := ⟨"CA:11657@RTC11657.2000105221.7", 6, 1⟩
  digest := "d7dc318d0d1b155accf4dafb16956f0bad87cf78cc244e0866b791e56e28076f"
  locator := "CA:11657@RTC11657.2000105221.7/6"
  words := "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or denial of a claim for refund."
  message := "Use the refund denial date."
  sample := "procedure-ca-11657"
  replay := 16808
  basis := "退税争议须从拒绝退税日计算，原例使用了申请日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11657."]
  lemma := "TaxLaw.ReviewProcedure.refund_trigger_and_mixed_issues"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:11657@RTC11657.2000105221.7#8.1» : Site where
  address := ⟨"CA:11657@RTC11657.2000105221.7", 8, 1⟩
  digest := "d7dc318d0d1b155accf4dafb16956f0bad87cf78cc244e0866b791e56e28076f"
  locator := "CA:11657@RTC11657.2000105221.7/8"
  words := "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-11657"
  replay := 16808
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11657."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:13220@RTC13220.199311423#7.0» : Site where
  address := ⟨"CA:13220@RTC13220.199311423", 7, 0⟩
  digest := "6b3f33c1b87895c572978973f90531d191179e7adc7ebdf68b3099f7bbcaa154"
  locator := "CA:13220@RTC13220.199311423/7"
  words := "(e) The period of limitation for allowing or making refunds or credits as provided under paragraph (2) of subdivision (a) of Section 13210 shall be the period of limitations for allowing or making refunds or credits of overpayments under Part 10.2 (commencing with Section 18401), except that the “date of cancellation or reduction of premium” shall be substituted for “date of overpayment.”"
  message := "Apply Part 10.2 refund limit from cancellation or reduction date"
  sample := "credits-ca-13220"
  replay := 13771
  basis := "按 §13210(a)(2) 核算溢额与已缴税，比较 §19306 的两个四年期与取消或减保之日起一年。特别期限另核。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13220.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13210.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19306."]
  lemma := "TaxLaw.ReviewProcedure.cancellation_controls_later_limit"
  rule := TaxLaw.ReviewProcedure.premiumRule

def «CA:17138.7@RTC17138.7.20251121#9.2» : Site where
  address := ⟨"CA:17138.7@RTC17138.7.20251121", 9, 2⟩
  digest := "2599618d1acc1345eda6566796185bcff280bc45d6739bbc0f66eea7b8089832"
  locator := "CA:17138.7@RTC17138.7.20251121/9"
  words := "(c) The settlement entity shall provide, upon request by the Franchise Tax Board or qualified taxpayer, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board or the qualified taxpayer."
  message := "A requested entity or claimant response is outstanding."
  sample := "corporate-ca-17138-7"
  replay := 15447
  basis := "按每名义务人和请求核对实际履行情况，同一笔支付仅作一次收入排除。默认记录中付款方已答复，申领人仍须按 FTB 要求提供资料。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17138.7."]
  lemma := "TaxLaw.ReviewCorporate.duty_only_when_response_outstanding"
  rule := TaxLaw.ReviewCorporate.generalProofSupplement false

def «CA:17158.3@RTC17158.3.2022312#3.2» : Site where
  address := ⟨"CA:17158.3@RTC17158.3.2022312", 3, 2⟩
  digest := "572ce042a497dd2aee05d396b6e02011eb5a1f103dd08bde3005a4ae6cf94daf"
  locator := "CA:17158.3@RTC17158.3.2022312/3"
  words := "(3) Paragraphs (2) and (3) of subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity."
  message := "Automatic preservation unavailable. Check separately permitted deductions."
  sample := "corporate-ca-17158-3"
  replay := 15460
  basis := "先判断公开交易身份和营业收入下降 25% 的门槛。门槛未达时，以原例已核可扣的 5,700 美元为起点，另填归属于免税演出场所补助的金额。该项分摊缺失时保留缺项。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17158.3.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17280.", "https://www.ftb.ca.gov/about-ftb/newsroom/covid-19/paycheck-protection-program-loan-forgiveness.html"]
  lemma := "TaxLaw.ReviewCorporate.separate_expenses_at_twenty_five_percent"
  rule := TaxLaw.ReviewCorporate.venueSupplement false

def «CA:17250@RTC17250.202623612#5.1» : Site where
  address := ⟨"CA:17250@RTC17250.202623612", 5, 1⟩
  digest := "350502c9a7a7c8b20d84eb8768e4e6506c5eee0cecead314f52628163f52541b"
  locator := "CA:17250@RTC17250.202623612/5"
  words := "(C) Every taxpayer claiming a depreciation deduction with respect to grapevines as described in this paragraph shall obtain a written certification from an independent state-certified integrated pest management adviser, or a state agricultural commissioner or adviser, that specifies that the replanting was necessary to restore a vineyard infested with phylloxera or Pierce’s disease. The taxpayer shall retain the certification for future audit purposes."
  message := "Missing independent written certification"
  sample := "income-ca-17250"
  replay := 11220
  basis := "按病害、替换年份和折旧方法认定分类及年限。可选独立认证顾问或州农业官员，另核验书面内容及保管。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250."]
  lemma := "TaxLaw.CaliforniaEvidence.signer_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CaliforniaEvidence.vineyard) (TaxLaw.CaliforniaEvidence.replanting)

def «CA:17302@RTC17302.202623623#0.6» : Site where
  address := ⟨"CA:17302@RTC17302.202623623", 0, 6⟩
  digest := "333f20d4f76631b0ffdc53ce20c36d9afcf0cbc50f50e13de5396a1822512928"
  locator := "CA:17302@RTC17302.202623623/0"
  words := "(a) In the case of a nonresident or part-year resident, the deduction provided by Section 215 of the Internal Revenue Code, relating to alimony, etc., payments, as it read on January 1, 2015, shall be allowed in computing “taxable income of a nonresident or part-year resident” in the same ratio (not to exceed 1.00) that California adjusted gross income (as defined in Section 17301.3), computed without regard to the alimony deduction, bears to total adjusted gross income (as defined in Section 17301.4), computed without regard to the alimony deduction."
  message := "Reconcile statute and form for resident-period payments"
  sample := "income-ca-17302"
  replay := 11218
  basis := "单份旧法合格文书及同一修改状态下的付款。按 §17301.3 和 540NR 分期间计量，并列出全年同一比例的差额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17302.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17301.3.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17301.4.", "https://www.ftb.ca.gov/forms/2025/2025-540nr-ca-instructions.html"]
  lemma := "TaxLaw.CaliforniaEvidence.resident_difference"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CaliforniaEvidence.support) (TaxLaw.CaliforniaEvidence.move)

def «CA:17509.5@RTC17509.5.2026856#1.2» : Site where
  address := ⟨"CA:17509.5@RTC17509.5.2026856", 1, 2⟩
  digest := "7d39c3ef8af46eed90e46e38879d7a194c3d7c61a1e7a4e5cf0202b24f1f9d52"
  locator := "CA:17509.5@RTC17509.5.2026856/1"
  words := "(b) The amount of the additional tax imposed under Section 530A(d)(2) of the Internal Revenue Code, relating to tax treatment of allowable distributions, as applicable for federal income tax purposes for the same taxable year, shall be computed using a rate of 2.5 percent in lieu of the rate provided in that section."
  message := "530A(d)(2) specifies basis. Confirm authority and additional-tax base"
  sample := "income-ca-17509-5"
  replay := 11260
  basis := "§530A(d)(2) 规定税基。原例超额返还的附加税在加州按 §17509.5(c) 排除。成长阶段结束后，普通 IRA 提前提款先从加州应税额中扣除适用 §72(t) 例外的部分，再按 §17085(c) 计算附加税。输出的分数以美分为单位。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17509.5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17085.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section530A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section72&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-25-68.pdf"]
  lemma := "TaxLaw.CaliforniaEvidence.no_growth_surcharge"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CaliforniaEvidence.retirement) (⟨2026,.growthExcess 20000 2800⟩)

def «CA:18748@RTC18748.202410004#3.1» : Site where
  address := ⟨"CA:18748@RTC18748.202410004", 3, 1⟩
  digest := "47f1d922552b55f77482654f288170cd1daaac6ca168eb522afc9bc1b8affdf7"
  locator := "CA:18748@RTC18748.202410004/3"
  words := "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred thousand dollars ($200,000)."
  message := "Confirm the article's start, any indexing and the §18873 minimum before excluding this fund."
  sample := "income-ca-18748"
  replay := 10741
  basis := "接入 FTB 刊载的首年、2025 年实收额、2025/26 年门槛。对照定额或上期指数、§18873 及指定的预测额。原例的预测仅供演算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18748.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18873.", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/protect-our-coasts-and-oceans.html"]
  lemma := "TaxLaw.ContributionEvidence.published_and_recomputed"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ContributionEvidence.minimum .coast) (TaxLaw.ContributionEvidence.trial .coast)

def «CA:18871@RTC18871.20031701#5.2» : Site where
  address := ⟨"CA:18871@RTC18871.20031701", 5, 2⟩
  digest := "ee77933a2b78b1ccdca502626976a5ebea9fddbc79c23d1d7a447bb139aa0bac"
  locator := "CA:18871@RTC18871.20031701/5"
  words := "(2) In the event an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis."
  message := "Verify approval and actual amount posted before transferring dollars or claiming a deduction."
  sample := "income-ca-18871"
  replay := 10761
  basis := "逐个基金校验核准入账美分、可用款总和及精确比例。原例 299 美元按 260 比 140 分为 194.35 和 104.65 美元。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18871."]
  lemma := "TaxLaw.ContributionEvidence.exact_posting"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ContributionEvidence.allocation) (TaxLaw.ContributionEvidence.underfunded)

def «CA:18898@RTC18898.2021965#6.1» : Site where
  address := ⟨"CA:18898@RTC18898.2021965", 6, 1⟩
  digest := "0f771efceb98430fb63f2fbf4adb24059b770a7125fe87c5c9fac0987b13f187"
  locator := "CA:18898@RTC18898.2021965/6"
  words := "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000) for the second calendar year after the first appearance of the School Supplies for Homeless Children Voluntary Tax Contribution Fund on the personal income tax return or the adjusted minimum contribution amount adjusted pursuant to subdivision (c)."
  message := "Confirm the article's start, any indexing and the §18873 minimum before excluding this fund."
  sample := "income-ca-18898"
  replay := 10751
  basis := "接入 FTB 刊载的首年、2025 年实收额、2025/26 年门槛。对照定额或上期指数、§18873 及指定的预测额。原例的预测仅供演算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18898.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18873.", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/school-supplies-for-homeless-children-fund.html"]
  lemma := "TaxLaw.ContributionEvidence.published_and_recomputed"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ContributionEvidence.minimum .supplies) (TaxLaw.ContributionEvidence.trial .supplies)

def «CA:18898@RTC18898.2021965#8.1» : Site where
  address := ⟨"CA:18898@RTC18898.2021965", 8, 1⟩
  digest := "0f771efceb98430fb63f2fbf4adb24059b770a7125fe87c5c9fac0987b13f187"
  locator := "CA:18898@RTC18898.2021965/8"
  words := "(1) The minimum estimated contribution amount for the calendar year shall be an amount equal to the product of the minimum estimated contribution amount for the calendar year multiplied by the inflation factor adjustment as specified in subparagraph (A) of paragraph (2) of subdivision (h) of Section 17041, rounded off to the nearest dollar."
  message := "Prior-year reading shown. §18898(c)(1) itself repeats the current year."
  sample := "income-ca-18898"
  replay := 10751
  basis := "接入 FTB 刊载的首年、2025 年实收额、2025/26 年门槛。对照定额或上期指数、§18873 及指定的预测额。原例的预测仅供演算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18898.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18873.", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/school-supplies-for-homeless-children-fund.html"]
  lemma := "TaxLaw.ContributionEvidence.published_and_recomputed"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ContributionEvidence.minimum .supplies) (TaxLaw.ContributionEvidence.trial .supplies)

def «CA:18900.4@RTC18900.4.20125334#4.1» : Site where
  address := ⟨"CA:18900.4@RTC18900.4.20125334", 4, 1⟩
  digest := "69d537316116f794fecf2057e1cd646de5a8a1a71293540bcd46ac3286c47a6e"
  locator := "CA:18900.4@RTC18900.4.20125334/4"
  words := "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000) for the second calendar year after the first appearance of the State Parks Protection Fund on the personal income tax return or the minimum contribution amount as adjusted pursuant to subdivision (b)."
  message := "Confirm the article's start, any indexing and the §18873 minimum before excluding this fund."
  sample := "income-ca-18900-4"
  replay := 10752
  basis := "接入 FTB 刊载的首年、2025 年实收额、2025/26 年门槛。对照定额或上期指数、§18873 及指定的预测额。原例的预测仅供演算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18900.4.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18873.", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html", "https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/state-parks-protection-fund-parks-pass-purchase.html"]
  lemma := "TaxLaw.ContributionEvidence.park_disagreement"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ContributionEvidence.minimum .parks) (TaxLaw.ContributionEvidence.trial .parks)

def «CA:19006@RTC19006.201650107#7.1» : Site where
  address := ⟨"CA:19006@RTC19006.201650107", 7, 1⟩
  digest := "c75322fef22f1e2b2d5faca3d5162290335192146d9d0d56aec9f1f6167f20ce"
  locator := "CA:19006@RTC19006.201650107/7"
  words := "(D) Shall not be effective if the gross income reportable on the return exceeds one hundred fifty thousand dollars ($150,000) or the amount of tax liability the spouse is relieved of exceeds seven thousand five hundred dollars ($7,500), unless a tax revision clearance certificate is obtained from the Franchise Tax Board and filed with the court."
  message := "FTB Publication 714 also instructs applicants owing over $7,500 to request clearance."
  sample := "procedure-ca-19006"
  replay := 18111
  basis := "计算单一年度欠款、配偶可获减免及证书门槛，分别给出法院命令生效条件和 FTB 714 申请指引。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19006.", "https://www.ftb.ca.gov/forms/misc/714.html"]
  lemma := "TaxLaw.ReviewProcedure.owed_and_relieved_are_different"
  rule := TaxLaw.ReviewProcedure.clearanceRule

def «CA:19045@RTC19045.199993112#1.1» : Site where
  address := ⟨"CA:19045@RTC19045.199993112", 1, 1⟩
  digest := "f11965abdf5e5e11e4c73729d10ef9fdecbfb8b9bbae66b2c97b53faf9ee3b72"
  locator := "CA:19045@RTC19045.199993112/1"
  words := "(b) (1) The Franchise Tax Board’s notice of action upon protest shall include the date determined by the Franchise Tax Board as the last day on which the taxpayer may file an appeal with the board."
  message := "Notice of action omitted the required last day."
  sample := "procedure-ca-19045"
  replay := 17916
  basis := "计算 2023 年版 OTA 通常邮寄期限，给明示的较晚日期效力，独立检查 FTB 告知期限的义务。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19045.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=15674.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=CCP&sectionNum=1013.", "https://ota.ca.gov/wp-content/uploads/sites/54/2023/08/OTAs-Rules-for-Tax-Appeals-effective-June-30-2023-rev2.pdf"]
  lemma := "TaxLaw.ReviewProcedure.omitted_notice_and_later_date"
  rule := TaxLaw.ReviewProcedure.actionRule

def «CA:19046@RTC19046.19933126#0.1» : Site where
  address := ⟨"CA:19046@RTC19046.19933126", 0, 1⟩
  digest := "e801112f3cc0a63b9a302ec7055e7e592943bc9b2bd7f277200c322d8789a0f6"
  locator := "CA:19046@RTC19046.19933126/0"
  words := "Two copies of the appeal and two copies of any supporting documents shall be addressed and mailed to the State Board of Equalization at Sacramento, California. Upon receipt of the appeal, the board shall provide one copy of the appeal and one copy of any supporting documents to the Franchise Tax Board at Sacramento, California."
  message := "Check successor Office of Tax Appeals filing procedures."
  sample := "procedure-ca-19046"
  replay := 17917
  basis := "按 OTA 2023 年规则核对书面上诉、递送方式、内容、错投和缺件补正期限。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19046.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=15674.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=CCP&sectionNum=1013.", "https://ota.ca.gov/wp-content/uploads/sites/54/2023/08/OTAs-Rules-for-Tax-Appeals-effective-June-30-2023-rev2.pdf"]
  lemma := "TaxLaw.ReviewProcedure.incomplete_appeal_has_cure_period"
  rule := TaxLaw.ReviewProcedure.deliveryRule

def «CA:19136.1@RTC19136.1.2009154#9.4» : Site where
  address := ⟨"CA:19136.1@RTC19136.1.2009154", 9, 4⟩
  digest := "b65a938afeddbe3e61776647cdfa39ac7a732dacd220d8d3db51125378f3cb89"
  locator := "CA:19136.1@RTC19136.1.2009154/9"
  words := "(b) Section 6654(d)(2)(C)(ii) of the Internal Revenue Code, relating to applicable percentage, is modified as follows:"
  message := "The regular annual requirement exceeds the final annualization target."
  sample := "income-ca-19136-1"
  replay := 10617
  basis := "以同一全年税额、年度豁免及上年安全港重建常规年度要求，按年化和追回规则重算四期。原例中拟填的 18,000 美元高于重算的 16,200 美元。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19136.1.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19136.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6654&num=0&edition=prelim", "https://www.ftb.ca.gov/forms/2025/2025-5805.pdf"]
  lemma := "TaxLaw.CaliforniaEvidence.recomputation_conserves"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CaliforniaEvidence.estimates) (TaxLaw.CaliforniaEvidence.estimatedYear)

def «CA:19166@RTC19166.20101447#0.3» : Site where
  address := ⟨"CA:19166@RTC19166.20101447", 0, 3⟩
  digest := "4b8274c8d223c580c6841d979c66b59d9a28cd529150cac141a9e835dc061cd2"
  locator := "CA:19166@RTC19166.20101447/0"
  words := "(a) A penalty shall be imposed for understatement of any taxpayer’s liability by a tax return preparer and shall be determined in accordance with Section 6694 of the Internal Revenue Code, relating to understatement of taxpayer’s liability by tax return preparer, except as otherwise provided."
  message := "FTB 1024 yields the following alternative amounts. Verify conformity date and governing percentage."
  sample := "procedure-ca-19166"
  replay := 18539
  basis := "依据税年追溯 §18402、§17024.5、§23051.5 和 IRC §6694 修订日，分别计算条文与 FTB 1024 的普通、故意或鲁莽罚额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19166.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18402.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17024.5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23051.5.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6694&num=0&edition=prelim", "https://www.ftb.ca.gov/forms/misc/1024.pdf#page=9", "https://www.ftb.ca.gov/about-ftb/data-reports-plans/Summary-of-Federal-Income-Tax-Changes/2015.pdf#page=274"]
  lemma := "TaxLaw.ReviewProcedure.conformity_changes_reckless_rate"
  rule := TaxLaw.ReviewProcedure.preparerRule

def «CA:19194@RTC19194.2011296280#8.1» : Site where
  address := ⟨"CA:19194@RTC19194.2011296280", 8, 1⟩
  digest := "bee2243ccdc284ba32b0b8739710bd2669ebd0eff74c5d5b3bec8cacd8975b46"
  locator := "CA:19194@RTC19194.2011296280/8"
  words := "(b) In the event that the Franchise Tax Board finds that the qualified entity has failed to comply under any of the circumstances which render the voluntary disclosure agreement null and void as set forth in subdivision (a), the limitation on assessment for any taxable years and the waiver of any penalties as provided for in paragraph (1) of subdivision (d) and subdivision (h) of Section 19191 shall not be binding on the Franchise Tax Board."
  message := "Check historical cross-reference to section 19191(h)."
  sample := "procedure-ca-19194"
  replay := 18552
  basis := "核对 §19194(a) 的事实与 FTB 裁定，再判断 §19191(d)(1) 的约束力。§19191(h) 实为生效时间，(e) 另规定签约前的预估税。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19194.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19191.", "https://www.ftb.ca.gov/forms/misc/4925.pdf"]
  lemma := "TaxLaw.ReviewProcedure.findings_and_qualified_amendment"
  rule := TaxLaw.ReviewProcedure.disclosureRule

def «CA:19225@RTC19225.19993481#1.2» : Site where
  address := ⟨"CA:19225@RTC19225.19993481", 1, 2⟩
  digest := "0dbc6b27f2e541d695636d8a0b6b26d6f28f7cad8852a625bd5ce23ef3df3207"
  locator := "CA:19225@RTC19225.19993481/1"
  words := "(2) The notice required under paragraph (1) shall be mailed in accordance with Section 2885 of the Civil Code no less than five business days after the day of the filing of the notice of lien."
  message := "Verify fifth business day, mailing date and Civil Code compliance."
  sample := "procedure-ca-19225"
  replay := 16874
  basis := "对照实存的税务留置权及寄出日，分别核对邮寄和通知内容。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19225.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=CIV&sectionNum=2885.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=21015.5."]
  lemma := "TaxLaw.ReviewProcedure.lien_filing_precedes_mailing"
  rule := TaxLaw.ReviewProcedure.lienMailRule

def «CA:19226@RTC19226.199993121#11.3» : Site where
  address := ⟨"CA:19226@RTC19226.199993121", 11, 3⟩
  digest := "86316c5ccea2ed92c94b078685f1029575d6ff0b5f15885de198eef10886825a"
  locator := "CA:19226@RTC19226.199993121/11"
  words := "(f) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review for requests made under subdivision (d). This administrative review shall not be subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code. If the administrative review determines that the Franchise Tax Board’s previous determination of the value of the interest of the state in the property for purposes of this section exceeds the actual value of the state’s interest, the board shall provide a refund of the amount deposited and a release of the bond, to the extent that the aggregate of the amounts thereof exceeds the value so determined. In the case of a refund issued pursuant to this subdivision, interest shall be allowed at the rate prescribed for overpayments from the date the Franchise Tax Board receives the amount to the date of refund."
  message := "Check deposit, refund and published rates."
  sample := "procedure-ca-19226"
  replay := 17275
  basis := "先扣除已返证券或存款，核对独立审查时限。对追加退回的存款按日复利，缺实际退款日时只核算截至观察日的部分。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19226.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19521.", "https://www.ftb.ca.gov/pay/penalties-and-interest/interest-and-estimate-penalty-rates.html"]
  lemma := "TaxLaw.ReviewProcedure.review_refund_and_observation"
  rule := TaxLaw.ReviewProcedure.refundRule

def «CA:19232@RTC19232.1998931448#0.3» : Site where
  address := ⟨"CA:19232@RTC19232.1998931448", 0, 3⟩
  digest := "a70d27bf1b12567e8f40becfb3421eff1e619ae6f61da597364703a95aee4cbd"
  locator := "CA:19232@RTC19232.1998931448/0"
  words := "The warrant shall be directed to any sheriff, marshal, or the Department of the California Highway Patrol and shall have the same force and effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same force and effect as a levy of and sale pursuant to a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-19232"
  replay := 16963
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19232.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19231.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19255."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .franchise

def «CA:19233@RTC19233.1998931449#0.3» : Site where
  address := ⟨"CA:19233@RTC19233.1998931449", 0, 3⟩
  digest := "6f615c9e1b6a7d1b0ae121d8b2d0989baac40c5f2c442bac29b91f6ba0616eb5"
  locator := "CA:19233@RTC19233.1998931449/0"
  words := "The Franchise Tax Board shall pay or advance to the sheriff, marshal, or the Department of the California Highway Patrol the same fees, commissions, and expenses as are provided by law for similar services pursuant to a writ of execution. The Franchise Tax Board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-19233"
  replay := 16980
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19233."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .franchiseBoard .requiredAdvanceOrPay true

def «CA:19442@RTC19442.20073091#9.2» : Site where
  address := ⟨"CA:19442@RTC19442.20073091", 9, 2⟩
  digest := "c3d791f74c7d149acbf1bfe670546323fe50fbe4e153d448c784e83e18717b28"
  locator := "CA:19442@RTC19442.20073091/9"
  words := "(III) Multiply the amount specified in subparagraph (A) for the immediately preceding calendar year, as adjusted under this paragraph, by the inflation adjustment factor determined in subclause (II), and round off the resulting product to the nearest one hundred dollars ($100)."
  message := "Check version dates, source and sequence of index observations."
  sample := "procedure-ca-19442"
  replay := 17815
  basis := "按 DIR 六月 CCPI 年度复算，另从 FTB 公布的 2020 年 $11,500 起算，对分歧做金额与审批资格双重核验。哈希对应的原例缺指数。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19442.", "https://www.ftb.ca.gov/tax-pros/law/ftb-notices/2020-03.pdf#page=6", "https://dir.ca.gov/oprl/cpi/entireccpi.pdf"]
  lemma := "TaxLaw.ReviewProcedure.transmitted_indexes_and_published_base"
  rule := TaxLaw.ReviewProcedure.settlementRule

def «CA:195.130@RTC195.130.20083865#0.5» : Site where
  address := ⟨"CA:195.130@RTC195.130.20083865", 0, 5⟩
  digest := "7ca8c6f687aac90f2b8c06ad0e49cc391e5c38f22238d13a381b868510d4f3f2"
  locator := "CA:195.130@RTC195.130.20083865/0"
  words := "(a) On or before June 30, 2009, the eligible county, as described in Section 195.128, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.129, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.128 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.129, the Controller shall allocate the amount of that excess to that eligible county."
  message := "Check conflicting roll years before any transfer. Remittance uses FY 2008–09 losses in the estimate section. Additional allocation uses the preceding FY 2007–08 specified at June 2009."
  sample := "procedure-ca-195-130"
  replay := 18224
  basis := "用两年度完整台账逐笔剔除不合资格的地块和教育项目，列出 2007–08 和 2008–09 补拨额并识别影响结果的财年分歧。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.130.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.128.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.129.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=170."]
  lemma := "TaxLaw.ReviewProcedure.both_disaster_roll_years"
  rule := TaxLaw.ReviewProcedure.wildfireRule false

def «CA:195.133@RTC195.133.20083868#0.5» : Site where
  address := ⟨"CA:195.133@RTC195.133.20083868", 0, 5⟩
  digest := "300aafe5e1612f202e0be6bb2471acf27e22a3343f00b67f4d43cbd11a23784b"
  locator := "CA:195.133@RTC195.133.20083868/0"
  words := "(a) On or before June 30, 2009, the eligible county, as described in Section 195.131, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.132, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.131 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.132, the Controller shall allocate the amount of that excess to that eligible county."
  message := "Check conflicting roll years before any transfer. Remittance uses FY 2008–09 losses in the estimate section. Additional allocation uses the preceding FY 2007–08 specified at June 2009."
  sample := "procedure-ca-195-133"
  replay := 18226
  basis := "用两年度完整台账逐笔剔除不合资格的地块和教育项目，列出 2007–08 和 2008–09 补拨额并识别影响结果的财年分歧。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.133.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.131.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.132.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=170."]
  lemma := "TaxLaw.ReviewProcedure.both_disaster_roll_years"
  rule := TaxLaw.ReviewProcedure.wildfireRule true

def «CA:19582.5@RTC19582.5.20048441#0.2» : Site where
  address := ⟨"CA:19582.5@RTC19582.5.20048441", 0, 2⟩
  digest := "055c80f3d8e923fe72a561183f0db2cbd5fd7f35bda6eb1e4d859878bafa9933"
  locator := "CA:19582.5@RTC19582.5.20048441/0"
  words := "(a) Notwithstanding any other law, a taxpayer filing as either a single taxpayer or as a head of household whose total income for the taxable year is one hundred thousand dollars ($100,000) or less, and taxpayers filing a joint return or a taxpayer filing as a qualifying widow or widower whose total income is two hundred thousand dollars ($200,000) or less, shall have the option to use Form 540 2EZ, or its successor form, as prepared by the Franchise Tax Board, to reflect the provisions of this section."
  message := "Check further form restrictions under the applicable year's instructions."
  sample := "procedure-ca-19582-5"
  replay := 18498
  basis := "按 FTB 2025 年 540 2EZ 手册核对收入种类、表内总额、受扶养人规则、工资门槛、减项、州外来源和允许抵免等。原例的额外 $1 超出手册上限。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19582.5.", "https://www.ftb.ca.gov/forms/2025/2025-540-2ez-booklet.html"]
  lemma := "TaxLaw.ReviewProcedure.booklet_limits_and_dependency"
  rule := TaxLaw.ReviewProcedure.shortRule

def «CA:19718@RTC19718.19933126#4.1» : Site where
  address := ⟨"CA:19718@RTC19718.19933126", 4, 1⟩
  digest := "1ab1f8d12a6046ed1087d21b87f050848742181baa575d871fe42ea93e152350"
  locator := "CA:19718@RTC19718.19933126/4"
  words := "The immunity from liability pursuant to this section shall apply only to facts disclosed in the wage statement or similar document provided on or after the effective date of this section and only until the date of the termination of the legalization provisions for agricultural and nonagricultural workers of the federal Immigration Reform and Control Act. However, the immunity from liability pursuant to this section shall continue until the cause of action is tolled by the applicable statute of limitations."
  message := "Establish the applicable historical section and agricultural or nonagricultural program dates."
  sample := "procedure-ca-19718"
  replay := 18516
  basis := "核查 1987 年第 1363 章原 §19421 的紧急生效日，用 IRCA 通常申请期计算，并独立核验早期裁罚、虚假文件和 EDD 发现。重开期间另核。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19718.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1987/87Vol3.PDF#page=1060", "https://www.uscis.gov/sites/default/files/err/L2%20-%20Legalization%20Application%20for%20Adjustment%20to%20Permanent%20Resident%20Status/Decisions_Issued_in_2024/NOV192024_01L2245.pdf#page=2", "https://www.justice.gov/osg/media/227036/dl?inline=#page=6"]
  lemma := "TaxLaw.ReviewProcedure.original_legalization_periods"
  rule := TaxLaw.ReviewProcedure.statementRule

def «CA:19853@RTC19853.20232772#0.2» : Site where
  address := ⟨"CA:19853@RTC19853.20232772", 0, 2⟩
  digest := "0a9fae3081a338d2ee412c927aad8af4e3b10ee8c25f6f93f3b55510775600cc"
  locator := "CA:19853@RTC19853.20232772/0"
  words := "(a) (1) An employer shall notify all employees that they may be eligible for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, within one week before or after, or at the same time, that the employer provides an annual wage summary, including, but not limited to, a Form W-2 or a Form 1099, to any employee."
  message := "Check proximity to the wage summary, first delivery route and substantial equivalence."
  sample := "procedure-ca-19853-rtc19853-20232772"
  replay := 18105
  basis := "区分 2029 年首次纸本通知与三月通知，单独检查距工资表七天的期限及通知主题。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19853.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19854."]
  lemma := "TaxLaw.ReviewProcedure.correct_medium_and_week"
  rule := TaxLaw.ReviewProcedure.notice2029Rule

def «CA:19854@RTC19854.20235511#12.1» : Site where
  address := ⟨"CA:19854@RTC19854.20235511", 12, 1⟩
  digest := "fc0f56fa5358454677f1ab3548bc97728f159f6a5040df641e17d594c72667ec"
  locator := "CA:19854@RTC19854.20235511/12"
  words := "Foster Youth Tax Credit (FYTC) – The FYTC is a refundable credit for former and current foster youth between 18 and 25 years of age who were in foster care while 13 years of age or older. The FYTC will not impact certain public assistance benefits."
  message := "Review substantial equivalence for this topic."
  sample := "procedure-ca-19854"
  replay := 18106
  basis := "核对 FYTC 可退性、年龄 18 至 25 岁、满 13 岁后寄养及对部分公共福利的影响。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19854.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19853."]
  lemma := "TaxLaw.ReviewProcedure.foster_credit_wording"
  rule := TaxLaw.ReviewProcedure.fosterRule

def «CA:20622@RTC20622.201539114#0.4» : Site where
  address := ⟨"CA:20622@RTC20622.201539114", 0, 4⟩
  digest := "6e7da8059be7d05c08effa49d6fe83d79076dae99d9e6c0835b387fa0447bd84"
  locator := "CA:20622@RTC20622.201539114/0"
  words := "The claim for postponement shall be filed after October 1 of the fiscal year in which the postponement is claimed and on or before February 10 of that fiscal year; if February 10th falls on Saturday, Sunday, or a legal holiday, the date is extended to the next business day."
  message := "SCO opens October 1. RTC specifies after October 1."
  sample := "income-ca-20622"
  replay := 10867
  basis := "分别核验法定日期、Controller 的 2025/26 申请窗口及个案受理事实。证明开窗冲突只可能出现在 10 月 1 日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20622.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20641.5.", "https://www.sco.ca.gov/ardtax_prop_tax_postponement.html", "https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf"]
  lemma := "TaxLaw.PropertyEvidence.opening_day"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.timing) (TaxLaw.PropertyEvidence.octoberCase)

def «CA:20630@RTC20630.201738727#3.1» : Site where
  address := ⟨"CA:20630@RTC20630.201738727", 3, 1⟩
  digest := "e30858335c30af58f99f19959e1856d555bab6014e3f156b25165629340c2bc8"
  locator := "CA:20630@RTC20630.201738727/3"
  words := "(2) A recognition agreement signed by the claimant and executed by an officer of the corporation which acknowledges the assignment of the proprietary lease and the pledging of the claimant’s shares in the corporation as security for postponement, and sets forth the rights and duties of the state, the corporation and the claimant with respect to such stock and the proprietary lease. The recognition agreement shall be in such form and contain such provisions as the Controller shall prescribe."
  message := "executed recognition and assignment of lease and stock"
  sample := "income-ca-20630"
  replay := 10873
  basis := "核对合作公寓双方签字、租约与股份担保、三方权义、格式、份额计算和邮寄。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20630."]
  lemma := "TaxLaw.PropertyEvidence.both_signatures"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.cooperative) (TaxLaw.PropertyEvidence.signed)

def «CA:20639.8@RTC20639.8.201889615#0.4» : Site where
  address := ⟨"CA:20639.8@RTC20639.8.201889615", 0, 4⟩
  digest := "da7d3d0b08e5f51f8681e1b42b9ea5dbaade1b354d374170cba15e85a60665d6"
  locator := "CA:20639.8@RTC20639.8.201889615/0"
  words := "The claim for postponement shall be filed after October 1 of the fiscal year in which the postponement is claimed and on or before February 10 of that fiscal year. If February 10 falls on Saturday, Sunday, or a legal holiday, the date is extended to the next business day."
  message := "SCO opens October 1. RTC specifies after October 1."
  sample := "income-ca-20639-8"
  replay := 10888
  basis := "分别核验法定日期、Controller 的 2025/26 申请窗口及个案受理事实。证明开窗冲突只可能出现在 10 月 1 日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20639.8.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20641.5.", "https://www.sco.ca.gov/ardtax_prop_tax_postponement.html", "https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf"]
  lemma := "TaxLaw.PropertyEvidence.opening_day"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.timing) (TaxLaw.PropertyEvidence.octoberCase)

def «CA:20640.6@RTC20640.6.201539131#1.1» : Site where
  address := ⟨"CA:20640.6@RTC20640.6.201539131", 1, 1⟩
  digest := "ce66cc447e32fde06004752154ccb1e9c19ed7758954ad9ef529f7fca0288068"
  locator := "CA:20640.6@RTC20640.6.201539131/1"
  words := "(b) The Controller shall cause to be recorded with the county recorder of the county in which the real property is located, a copy of any instrument creating a security interest, which shall include applicable consent forms, in favor of the state. The instrument shall contain a legal description of the real property subject to the possessory interest; and, if the legal description of the possessory interest describes an area less than the entire property ownership, the notice or document shall also contain a reference to the record of the acquisition instrument to the entire parcel from which the possessory interest was created. The priority of the security interest shall be as of the date of recordation."
  message := "Record the security, description, consent and any required whole-parcel reference with the county."
  sample := "income-ca-20640-6"
  replay := 10900
  basis := "核对县登记、同意书与法律描述。部分占有权益另须整宗取得记录，优先日期为登记日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20640.6."]
  lemma := "TaxLaw.PropertyEvidence.record_reference"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.security) (TaxLaw.PropertyEvidence.parcel)

def «CA:20640.8@RTC20640.8.201539133#0.4» : Site where
  address := ⟨"CA:20640.8@RTC20640.8.201539133", 0, 4⟩
  digest := "3f883b7a86dfe87969602b7be7030950ec27dbd405ac68d4986f338ea322c3ad"
  locator := "CA:20640.8@RTC20640.8.201539133/0"
  words := "The claim for postponement shall be filed after October 1 of the fiscal year in which postponement is claimed and on or before February 10 of such fiscal year. If February 10th falls on Saturday, Sunday or a legal holiday, the date is extended to the next business day."
  message := "SCO opens October 1. RTC specifies after October 1."
  sample := "income-ca-20640-8"
  replay := 10902
  basis := "分别核验法定日期、Controller 的 2025/26 申请窗口及个案受理事实。证明开窗冲突只可能出现在 10 月 1 日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20640.8.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20641.5.", "https://www.sco.ca.gov/ardtax_prop_tax_postponement.html", "https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf"]
  lemma := "TaxLaw.PropertyEvidence.opening_day"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.timing) (TaxLaw.PropertyEvidence.octoberCase)

def «CA:21019@RTC21019.199760016#1.1» : Site where
  address := ⟨"CA:21019@RTC21019.199760016", 1, 1⟩
  digest := "45148ff15ff506f41a0dd7f14c7178427826b2804d8fbed43f9fd19b8fd44660"
  locator := "CA:21019@RTC21019.199760016/1"
  words := "(b) The lien shall not be filed or recorded if the taxpayer demonstrates to the board by substantial evidence, within 30 days after receiving the notice, that a filing or recording of a lien would be in error. The preliminary notice required by this section shall not apply to jeopardy assessments authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2."
  message := "Check the order of filing and proof. If already filed, determine error and apply the release procedures in (c)."
  sample := "procedure-ca-21019"
  replay := 16882
  basis := "按证明提交日、付款和分期状态判断不得登记留置权的情形。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=21019.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19008."]
  lemma := "TaxLaw.ReviewProcedure.proof_order_and_agreement"
  rule := TaxLaw.ReviewProcedure.filingRule

def «CA:23332.5@RTC23332.5.199760570#0.0» : Site where
  address := ⟨"CA:23332.5@RTC23332.5.199760570", 0, 0⟩
  digest := "2537d6bc2338ef9b3581352ba0c2a3dbb5b3257ac67c7cea143b51ac09e12de1"
  locator := "CA:23332.5@RTC23332.5.199760570/0"
  words := "If a financial corporation ceases doing business, dissolves, or withdraws from the state during any taxable year, the tax for the taxable year during which cessation of doing business, dissolution or withdrawal occurs shall be computed as prescribed by subdivision (b) or (d) of Section 23183, 23183.1, or 23183.2."
  message := "Apply §§23183, 23183.1 and 23183.2. Check the obsolete reference to §23183(d)."
  sample := "corporate-ca-23332-5"
  replay := 14828
  basis := "现行 §23183 以 (c) 为末款。以 AB 1843 §§52–54 明文规定的净所得年度、终业、过渡年和清算规则计算。补充公司行业、所得、最低税、终业或注销日期及是否重复计入。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23332.5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23183.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23183.1.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23183.2.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23186.", "https://www.leginfo.ca.gov/pub/99-00/bill/asm/ab_1801-1850/ab_1843_bill_20000929_chaptered.pdf#page=62", "https://www.ftb.ca.gov/forms/2025/2025-100-booklet.html"]
  lemma := "TaxLaw.ReviewCorporate.financial_dissolution_uses_income_once"
  rule := TaxLaw.ReviewCorporate.closingFinance

def «CA:24308.3@RTC24308.3.2022318#3.2» : Site where
  address := ⟨"CA:24308.3@RTC24308.3.2022318", 3, 2⟩
  digest := "bce17f2a95d200fb01850470960087134d9a83ba3b5ee10be3012b2c5a625789"
  locator := "CA:24308.3@RTC24308.3.2022318/3"
  words := "(3) Paragraphs (2) and (3) of subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity."
  message := "Automatic preservation unavailable. Check separately permitted deductions."
  sample := "corporate-ca-24308-3"
  replay := 15461
  basis := "先判断公开交易身份和营业收入下降 25% 的门槛。门槛未达时，以原例已核可扣的 5,700 美元为起点，另填归属于免税演出场所补助的金额。该项分摊缺失时保留缺项。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24308.3.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24425.", "https://www.ftb.ca.gov/about-ftb/newsroom/covid-19/paycheck-protection-program-loan-forgiveness.html"]
  lemma := "TaxLaw.ReviewCorporate.separate_expenses_at_twenty_five_percent"
  rule := TaxLaw.ReviewCorporate.venueSupplement true

def «CA:24309.1@RTC24309.1.20228413#9.3» : Site where
  address := ⟨"CA:24309.1@RTC24309.1.20228413", 9, 3⟩
  digest := "f25c893f9e8ff7a74a32b978cb14956e2091b1f02e62d697089b3c36255d4a37"
  locator := "CA:24309.1@RTC24309.1.20228413/9"
  words := "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board."
  message := "Corporate payer definition references Thomas Fire subparagraphs only. Review Woolsey records duty."
  sample := "corporate-ca-24309-1"
  replay := 15448
  basis := "Woolsey 支付符合排除条件。§24309.1(b)(3) 的字面范围仅提到 Thomas，FTB 的 SB 1246 分析提到两场火灾。2021 至 2029 年也适用 §24309.2 时，后者独立规定付款方和申领人义务。早年的付款方范围冲突另列。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24309.1.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24309.2.", "https://www.ftb.ca.gov/tax-pros/law/legislation/2021-2022/SB1246-FINAL.pdf"]
  lemma := "TaxLaw.ReviewCorporate.edison_and_general_overlap"
  rule := TaxLaw.ReviewCorporate.edisonSupplement

def «CA:24309.2@RTC24309.2.20251122#8.2» : Site where
  address := ⟨"CA:24309.2@RTC24309.2.20251122", 8, 2⟩
  digest := "79bb28725ba0a243ebf10c13dd7778d1260fab61517084068aca08609143d595"
  locator := "CA:24309.2@RTC24309.2.20251122/8"
  words := "(c) The settlement entity shall provide, upon request by the Franchise Tax Board or qualified taxpayer, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board or the qualified taxpayer."
  message := "A requested entity or claimant response is outstanding."
  sample := "corporate-ca-24309-2"
  replay := 15449
  basis := "按每名义务人和请求核对实际履行情况，同一笔支付仅作一次收入排除。默认记录中付款方已答复，申领人仍须按 FTB 要求提供资料。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24309.2."]
  lemma := "TaxLaw.ReviewCorporate.duty_only_when_response_outstanding"
  rule := TaxLaw.ReviewCorporate.generalProofSupplement true

def «CA:24949.5@RTC24949.5.20101478#3.1» : Site where
  address := ⟨"CA:24949.5@RTC24949.5.20101478", 3, 1⟩
  digest := "ce51e22df60eb4e10031b323f3cce0344f97f27018cb38ba45f9388caa59d36a"
  locator := "CA:24949.5@RTC24949.5.20101478/3"
  words := "(d) For purposes of Sections 24943 to 24946, inclusive, Section 1033(k) of the Internal Revenue Code, relating to sales or exchanges under certain hazard mitigation programs, shall apply, except as otherwise provided."
  message := "Verify historical §1033 lettering, incorporation date and program."
  sample := "corporate-ca-24949-5"
  replay := 15707
  basis := "联读 §§24949.5(c)、(d) 和接轨日，2014 年联邦修法将减灾从 (k) 移至 (j)。两编号均在州法援引范围内。减灾须为相关联邦方案向列举政府转让，旧 FCC 交易另核日期、认证与后续税负影响。若提供 2025 年 C 公司营业土地有偿转让及直接购置事实，按两地有效选择、购置期限、关联方和认可成本核算。原地块在联邦宣布的灾区并因该灾害转换时，营业用途类型的有形财产视为用途相似。将各自确认的收益计入当期税额。§24944(a)(2) 提及 §24947，而 §24947(c) 转引 1953 年前的规定。州税基列出成本和扣除递延收益后的两种候选值，单独待核。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24949.5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17024.5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23051.5.", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapO-partIII-sec1033.htm", "https://www.govinfo.gov/content/pkg/PLAW-113publ295/html/PLAW-113publ295.htm", "https://www.govinfo.gov/content/pkg/PLAW-104publ7/pdf/PLAW-104publ7.pdf", "https://www.govinfo.gov/content/pkg/PLAW-109publ7/html/PLAW-109publ7.htm", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24912.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24943.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24944.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24947.", "https://uscode.house.gov/us/usc/119-138/t26/s1033/", "https://www.irs.gov/publications/p544"]
  lemma := "TaxLaw.MitigationSale.both_returns"
  rule := TaxLaw.MitigationSale.worksheet

def «CA:287@RTC287.20255494#0.1» : Site where
  address := ⟨"CA:287@RTC287.20255494", 0, 1⟩
  digest := "f8623ef11c05dd18f42bdb962ae71817f266263014b9e8e0bc935526d57c5c9e"
  locator := "CA:287@RTC287.20255494/0"
  words := "(a) For property impacted by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, or the 2024 Mountain Fire or Franklin Fire, for which the Governor proclaimed a state of emergency, if the property received an exemption under this chapter for the 2025 calendar year and is no longer being utilized exclusively for the exempt purposes due to the damage or destruction of the property from the fires, the property shall be deemed to be used exclusively for the exempt purposes in compliance with this chapter if all of the following conditions are met:"
  message := "Determine commencement of reconstruction by the cutoff."
  sample := "income-ca-287"
  replay := 11549
  basis := "分别核验税收留置日期和能证明启动重建程序的日期。在期限内仍缺将来事实时保持待核。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=287.", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB663"]
  lemma := "TaxLaw.PropertyEvidence.distinct_lien_and_start_dates"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PropertyEvidence.fire) (TaxLaw.PropertyEvidence.rebuilt)

def «CA:30146@RTC30146.19591040#0.3» : Site where
  address := ⟨"CA:30146@RTC30146.19591040", 0, 3⟩
  digest := "ec86c0f761ce5b5a80c9cfff24594d704d3f05b31c80cca63ae16fd2e3117914"
  locator := "CA:30146@RTC30146.19591040/0"
  words := "Upon receipt of a certificate of the board setting forth the amount of a distributor’s delinquencies, the State Treasurer shall pay to the board the amount so certified from the money deposited with him by the distributor or from the amounts received from the sale of bonds or other obligations deposited with the Treasurer by the distributor. Securities deposited with the State Treasurer which have a prevailing market price may be sold by him for the purposes of this section at private sale at a price not lower than the prevailing market price thereof."
  message := "Deposits and proceeds on hand do not cover the full amount certified."
  sample := "procedure-ca-30146"
  replay := 17727
  basis := "认证欠额、实收现金和卖款、未覆盖差额与拟售价格分别计算。仅 §30146 要求分销商身份。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30146."]
  lemma := "TaxLaw.ReviewProcedure.cash_proceeds_and_unfunded"
  rule := TaxLaw.ReviewProcedure.securityRule true

def «CA:30185@RTC30185.20162574#0.3» : Site where
  address := ⟨"CA:30185@RTC30185.20162574", 0, 3⟩
  digest := "d4a59902198680489d9cf84bf039dc515db558d6e3cea3b63e95860254d26c9a"
  locator := "CA:30185@RTC30185.20162574/0"
  words := "(a) Except as provided in subdivision (b) and otherwise provided in Section 30172, the board for good cause may extend for not to exceed one month the time for making any report or return or paying any amount of tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted."
  message := "Check statutory basis, request, due date and actual grant."
  sample := "procedure-ca-30185"
  replay := 16945
  basis := "延期支付税票的通常路径适用 §30172 的五天规定。分别核算一般及灾害期限、是否批准与利息。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30185.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30172.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6591.5."]
  lemma := "TaxLaw.ReviewProcedure.different_extension_bases"
  rule := TaxLaw.ReviewProcedure.tobaccoRule

def «CA:30225@RTC30225.202449938#0.1» : Site where
  address := ⟨"CA:30225@RTC30225.202449938", 0, 1⟩
  digest := "5237fd4a1a5695e3b5a35d2fe3c14c78acd799d2e620b483b4e76e80ac149f15"
  locator := "CA:30225@RTC30225.202449938/0"
  words := "Promptly after making its determination the department shall give to the person written notice of its estimate and determination, and of the penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-30225"
  replay := 16761
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30225."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .withPenalty

def «CA:30264@RTC30264.19591040#0.6» : Site where
  address := ⟨"CA:30264@RTC30264.19591040", 0, 6⟩
  digest := "b51e7e3e0efa5f0db0b438d29877558873667cdada90587ee98aed4a3648ca5b"
  locator := "CA:30264@RTC30264.19591040/0"
  words := "All determinations made by the board under Article 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-30264"
  replay := 17638
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §30354 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30264.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30201.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30354.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "30264" "30201"

def «CA:30322@RTC30322.198060054#0.2» : Site where
  address := ⟨"CA:30322@RTC30322.198060054", 0, 2⟩
  digest := "77973e0f02d0c64ceb120aab0689e5b9004e9f3ac55ef36db05a74554e1a91cb"
  locator := "CA:30322@RTC30322.198060054/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-30322"
  replay := 17204
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30322.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30241.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "30322" ["30241"]

def «CA:30342@RTC30342.1996872154#0.3» : Site where
  address := ⟨"CA:30342@RTC30342.1996872154", 0, 3⟩
  digest := "28cd780071950e8c4d77918bd53db258ec533a0464cadd9a51225d463306bc37"
  locator := "CA:30342@RTC30342.1996872154/0"
  words := "The board shall pay the sheriff or marshal, upon the completion of his or her services pursuant to a warrant, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-30342"
  replay := 16981
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30342."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .uponCompletion false

def «CA:30458.9@RTC30458.9.2000105229#3.1» : Site where
  address := ⟨"CA:30458.9@RTC30458.9.2000105229", 3, 1⟩
  digest := "3abdc8c870c0b30a42b2aea4cf4d9fe231249c940481ae191adeffa1c60d7986"
  locator := "CA:30458.9@RTC30458.9.2000105229/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-30458-9"
  replay := 16809
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30458.9."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false true

def «CA:30458.9@RTC30458.9.2000105229#8.1» : Site where
  address := ⟨"CA:30458.9@RTC30458.9.2000105229", 8, 1⟩
  digest := "3abdc8c870c0b30a42b2aea4cf4d9fe231249c940481ae191adeffa1c60d7986"
  locator := "CA:30458.9@RTC30458.9.2000105229/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-30458-9"
  replay := 16809
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30458.9."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false true

def «CA:32106@RTC32106.19551842#0.3» : Site where
  address := ⟨"CA:32106@RTC32106.19551842", 0, 3⟩
  digest := "a93793d51e1a01085509bca9f47ee979318e70d1e75e7299bf28568d5e41d860"
  locator := "CA:32106@RTC32106.19551842/0"
  words := "Upon receipt of a certificate of the board setting forth the amount of a taxpayer’s delinquencies, the State Treasurer shall pay to the board the amount so certified from the money deposited with him by the taxpayer or from the amounts received from the sale of bonds or other obligations deposited with the Treasurer by the taxpayer. Securities deposited with the State Treasurer which have a prevailing market price may be sold by him for the purposes of this section at private sale at a price not lower than the prevailing market price thereof."
  message := "Deposits and proceeds on hand do not cover the full amount certified."
  sample := "procedure-ca-32106"
  replay := 17728
  basis := "认证欠额、实收现金和卖款、未覆盖差额与拟售价格分别计算。仅 §30146 要求分销商身份。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32106."]
  lemma := "TaxLaw.ReviewProcedure.cash_proceeds_and_unfunded"
  rule := TaxLaw.ReviewProcedure.securityRule false

def «CA:32305@RTC32305.1967881#0.6» : Site where
  address := ⟨"CA:32305@RTC32305.1967881", 0, 6⟩
  digest := "42ce1351b9d83d7ea109eea458ae25c3811287f02c2577b79c4653986621c5a8"
  locator := "CA:32305@RTC32305.1967881/0"
  words := "All amounts determined to be due by the board under Article 2 or 3 of this chapter are due and payable at the time they become final, and if not paid when due and payable, there shall be added thereto a penalty of 10 percent of the amount determined to be due."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-32305"
  replay := 17639
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §32389 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32305.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32271.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32389.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "32305" "32271"

def «CA:32363@RTC32363.198060059#0.2» : Site where
  address := ⟨"CA:32363@RTC32363.198060059", 0, 2⟩
  digest := "a884bdf3eb86730c0f3a897ba9c6756947b71b399461d29c3529cb4cebad50d3"
  locator := "CA:32363@RTC32363.198060059/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-32363"
  replay := 17205
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32363.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32311.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "32363" ["32311"]

def «CA:32366@RTC32366.1996872156#0.3» : Site where
  address := ⟨"CA:32366@RTC32366.1996872156", 0, 3⟩
  digest := "7b21cb9f1bf6be848df6210ef457fddc20fc40269efb6f8f4c990eba49091a58"
  locator := "CA:32366@RTC32366.1996872156/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-32366"
  replay := 16982
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32366."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:32469@RTC32469.2000105237#3.1» : Site where
  address := ⟨"CA:32469@RTC32469.2000105237", 3, 1⟩
  digest := "c91332507a5258d900b08be57976c7cb078abda59722c3d0c74a58cd868cdaa6"
  locator := "CA:32469@RTC32469.2000105237/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-32469"
  replay := 16803
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32469."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:32469@RTC32469.2000105237#8.1» : Site where
  address := ⟨"CA:32469@RTC32469.2000105237", 8, 1⟩
  digest := "c91332507a5258d900b08be57976c7cb078abda59722c3d0c74a58cd868cdaa6"
  locator := "CA:32469@RTC32469.2000105237/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-32469"
  replay := 16803
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32469."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:38425@RTC38425.202449959#0.1» : Site where
  address := ⟨"CA:38425@RTC38425.202449959", 0, 1⟩
  digest := "1e2f346c615fb66b2f3b387476d7b93ae8e2db58c6ad4c0bb5f6d4700ccd3142"
  locator := "CA:38425@RTC38425.202449959/0"
  words := "Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-38425"
  replay := 16758
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38425."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .withPenalty

def «CA:38446@RTC38446.1976176#0.6» : Site where
  address := ⟨"CA:38446@RTC38446.1976176", 0, 6⟩
  digest := "e48e8b6659686c5ccb0ca315fbe74570cc892968a8991978217766c60601380c"
  locator := "CA:38446@RTC38446.1976176/0"
  words := "All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-38446"
  replay := 17640
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §38504 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38446.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38411.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38504.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "38446" "38411"

def «CA:38532@RTC38532.198060062.4#0.2» : Site where
  address := ⟨"CA:38532@RTC38532.198060062.4", 0, 2⟩
  digest := "f13c62ac4dbc00731c27a6a2e512c3f8987545b975c22c2e6955298bde44061a"
  locator := "CA:38532@RTC38532.198060062.4/0"
  words := "(a) If any amount required to be paid to the state under this part is not paid at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-38532"
  replay := 17206
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38532.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38431.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "38532" ["38431"]

def «CA:38542@RTC38542.1996872158#0.3» : Site where
  address := ⟨"CA:38542@RTC38542.1996872158", 0, 3⟩
  digest := "f8fcd988f3d0f6cae534c6ad0cb215431ffe72204e380d6a55044b1b7e85dc93"
  locator := "CA:38542@RTC38542.1996872158/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-38542"
  replay := 16983
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38542."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:38708@RTC38708.2000105239.5#3.1» : Site where
  address := ⟨"CA:38708@RTC38708.2000105239.5", 3, 1⟩
  digest := "17f2cbc32e5cb333763cfdf8ddb0ea9ccda9b76b88911c16f6b9328f6e55e402"
  locator := "CA:38708@RTC38708.2000105239.5/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-38708"
  replay := 16810
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38708."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:38708@RTC38708.2000105239.5#6.1» : Site where
  address := ⟨"CA:38708@RTC38708.2000105239.5", 6, 1⟩
  digest := "17f2cbc32e5cb333763cfdf8ddb0ea9ccda9b76b88911c16f6b9328f6e55e402"
  locator := "CA:38708@RTC38708.2000105239.5/6"
  words := "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or denial of a claim for refund."
  message := "Use the refund denial date."
  sample := "procedure-ca-38708"
  replay := 16810
  basis := "退税争议须从拒绝退税日计算，原例使用了申请日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38708."]
  lemma := "TaxLaw.ReviewProcedure.refund_trigger_and_mixed_issues"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:38708@RTC38708.2000105239.5#8.1» : Site where
  address := ⟨"CA:38708@RTC38708.2000105239.5", 8, 1⟩
  digest := "17f2cbc32e5cb333763cfdf8ddb0ea9ccda9b76b88911c16f6b9328f6e55e402"
  locator := "CA:38708@RTC38708.2000105239.5/8"
  words := "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-38708"
  replay := 16810
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38708."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule true false

def «CA:40085@RTC40085.202449969#0.1» : Site where
  address := ⟨"CA:40085@RTC40085.202449969", 0, 1⟩
  digest := "dea7633eae45c28e2d14dd06a0fef3067765a73f6cd1d20e19f2cc80df69fdcc"
  locator := "CA:40085@RTC40085.202449969/0"
  words := "Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-40085"
  replay := 16759
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40085."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .withPenalty

def «CA:40096@RTC40096.1993589163#0.6» : Site where
  address := ⟨"CA:40096@RTC40096.1993589163", 0, 6⟩
  digest := "3a4405c267d634c47743717e90c628fdaedf04e2f148fabe1f570f21b8e79436"
  locator := "CA:40096@RTC40096.1993589163/0"
  words := "All determinations made by the board under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081) are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-40096"
  replay := 17641
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §40167 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40096.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40071.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40167.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "40096" "40071"

def «CA:40158@RTC40158.1982158928#0.2» : Site where
  address := ⟨"CA:40158@RTC40158.1982158928", 0, 2⟩
  digest := "15c8c7e14a871dbc67db38d9c138f6514bfd369266760eb443b4f62e17cb0dc6"
  locator := "CA:40158@RTC40158.1982158928/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-40158"
  replay := 17207
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40158.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "40158" []

def «CA:40161@RTC40161.1996872159#0.3» : Site where
  address := ⟨"CA:40161@RTC40161.1996872159", 0, 3⟩
  digest := "b0a4053accd324d425d1f251afdd03cc2f2f25e0137c65f3c31c12ba70353bcc"
  locator := "CA:40161@RTC40161.1996872159/0"
  words := "At any time within five years after any person is delinquent in the payment of any amount required to be paid under this part the board or its authorized representative may issue a warrant for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy and a sale pursuant to a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-40161"
  replay := 16967
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40161."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .energy

def «CA:40162@RTC40162.1996872160#0.3» : Site where
  address := ⟨"CA:40162@RTC40162.1996872160", 0, 3⟩
  digest := "371370018531c8812579d5ed0db933cb2fed7279edcbd877a3f1ff5163bcf582"
  locator := "CA:40162@RTC40162.1996872160/0"
  words := "The board shall pay the sheriff or marshal, upon the completion of his or her services pursuant to a warrant, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-40162"
  replay := 16984
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40162."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .uponCompletion false

def «CA:40209@RTC40209.2000105247#3.1» : Site where
  address := ⟨"CA:40209@RTC40209.2000105247", 3, 1⟩
  digest := "0f58466c7e1915c320029a75eb2f16001338235a91070f148b10ee13d1332ec2"
  locator := "CA:40209@RTC40209.2000105247/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-40209"
  replay := 16804
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40209."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:40209@RTC40209.2000105247#8.1» : Site where
  address := ⟨"CA:40209@RTC40209.2000105247", 8, 1⟩
  digest := "0f58466c7e1915c320029a75eb2f16001338235a91070f148b10ee13d1332ec2"
  locator := "CA:40209@RTC40209.2000105247/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-40209"
  replay := 16804
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40209."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:41084@RTC41084.202449975#0.1» : Site where
  address := ⟨"CA:41084@RTC41084.202449975", 0, 1⟩
  digest := "0a4aecc683f315ca8c6cc6820acc3b669b374b7918d65bd595413a72e37aea82"
  locator := "CA:41084@RTC41084.202449975/0"
  words := "Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-41084"
  replay := 16760
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41084."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .withPenalty

def «CA:41090@RTC41090.202143292#0.6» : Site where
  address := ⟨"CA:41090@RTC41090.202143292", 0, 6⟩
  digest := "4bee2a2e4062c193cdf48e0b79c9430628d2d19cfe859ea5adfc12ce7d6785b6"
  locator := "CA:41090@RTC41090.202143292/0"
  words := "All determinations made by the department under Article 3 or 4 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-41090"
  replay := 17642
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §41127.6 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41090.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41070.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41127.6.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "41090" "41070"

def «CA:41124.1@RTC41124.1.2021432121#0.2» : Site where
  address := ⟨"CA:41124.1@RTC41124.1.2021432121", 0, 2⟩
  digest := "767da670dd0130ae6195bc84b25e5dfa1dfdb093624567750fdd6b3930d8c691"
  locator := "CA:41124.1@RTC41124.1.2021432121/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-41124-1"
  replay := 17208
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41124.1.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "41124.1" []

def «CA:41125@RTC41125.2021432122#0.3» : Site where
  address := ⟨"CA:41125@RTC41125.2021432122", 0, 3⟩
  digest := "82bf42383e80d5854caa225a5ce1c92a964cd11e8ab95f5faa53f0a56ae46ccf"
  locator := "CA:41125@RTC41125.2021432122/0"
  words := "At any time within five years after any person is delinquent in the payment of any amount required to be paid under this part the department or its authorized representative may issue a warrant for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy and a sale pursuant to a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-41125"
  replay := 16968
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41125."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .emergency

def «CA:41126@RTC41126.2021432123#0.3» : Site where
  address := ⟨"CA:41126@RTC41126.2021432123", 0, 3⟩
  digest := "1db99d51b83bd0772869f161dd71528013c88d29763a726000ea75a21ebbfd85"
  locator := "CA:41126@RTC41126.2021432123/0"
  words := "The department shall pay the sheriff or marshal upon the completion of that person’s services pursuant to a warrant, the same fees, commissions, and expenses for that person’s services as are provided by law for similar services pursuant to a writ of execution. The department, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-41126"
  replay := 16985
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41126."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .department .uponCompletion false

def «CA:41169@RTC41169.2021432147#3.1» : Site where
  address := ⟨"CA:41169@RTC41169.2021432147", 3, 1⟩
  digest := "f0ed30a26abf81054cf1ba79581887c2cda6dd85bc0e9371e3dce1d305963c3b"
  locator := "CA:41169@RTC41169.2021432147/3"
  words := "(3) The department decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the department in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-41169"
  replay := 16805
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41169."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:41169@RTC41169.2021432147#8.1» : Site where
  address := ⟨"CA:41169@RTC41169.2021432147", 8, 1⟩
  digest := "f0ed30a26abf81054cf1ba79581887c2cda6dd85bc0e9371e3dce1d305963c3b"
  locator := "CA:41169@RTC41169.2021432147/8"
  words := "(d) Any proposed award by the department pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-41169"
  replay := 16805
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41169."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:43152.7@RTC43152.7.20247251#2.2» : Site where
  address := ⟨"CA:43152.7@RTC43152.7.20247251", 2, 2⟩
  digest := "e7ae7ecf74ceb9fefd0728c45fcf79115f4e0c0d6117a7ac8b4669739a597870"
  locator := "CA:43152.7@RTC43152.7.20247251/2"
  words := "(b) Every generator subject to the generation and handling fee imposed pursuant to Sections 25205.5 and 25205.5.2 of the Health and Safety Code shall file a fiscal year return, accompanying the second installment payment required pursuant to subdivision (a), in the form prescribed by the California Department of Tax and Fee Administration, and pay the proper amount of fee due. Returns shall be filed with the California Department of Tax and Fee Administration using electronic media and authenticated in a form or pursuant to methods as may be prescribed by the California Department of Tax and Fee Administration."
  message := "Verify filing with the second installment, format, authentication and timing."
  sample := "procedure-ca-43152-7"
  replay := 17668
  basis := "核对两期截止日和实付份额，逐项检查第二期随附的电子表格、认证与迟报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43152.7.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43053.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=HSC&sectionNum=25205.5."]
  lemma := "TaxLaw.ReviewProcedure.electronic_filing_and_actual_payment"
  rule := TaxLaw.ReviewProcedure.wasteRule

def «CA:43306@RTC43306.198249634#0.6» : Site where
  address := ⟨"CA:43306@RTC43306.198249634", 0, 6⟩
  digest := "924b0530f74fc22d111e4547e9cb65835190dc0aa49ab52fdb7ac26cb63d0dd0"
  locator := "CA:43306@RTC43306.198249634/0"
  words := "All amounts determined to be due by the board under Article 2 (commencing with Section 43201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-43306"
  replay := 17643
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §43448 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43306.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43201.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43448.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "43306" "43201"

def «CA:43413@RTC43413.19817563#0.2» : Site where
  address := ⟨"CA:43413@RTC43413.19817563", 0, 2⟩
  digest := "a8a68b02b01a0b6fee70630c43c00688e74cb1eb4c7bb7862facb82a9afcb72f"
  locator := "CA:43413@RTC43413.19817563/0"
  words := "(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-43413"
  replay := 17209
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43413.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43350.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "43413" ["43350"]

def «CA:43422@RTC43422.1996872164#0.3» : Site where
  address := ⟨"CA:43422@RTC43422.1996872164", 0, 3⟩
  digest := "21d66e96d63a14d172dc806cce38e2055fea6a5c47d66e68b9df9b95c399989c"
  locator := "CA:43422@RTC43422.1996872164/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-43422"
  replay := 16986
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43422."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:43520@RTC43520.2000105263#3.1» : Site where
  address := ⟨"CA:43520@RTC43520.2000105263", 3, 1⟩
  digest := "49ec6605a36b3b3c46b38b61b4c653ad47552882a44f142e2a00bfe90bcadf77"
  locator := "CA:43520@RTC43520.2000105263/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-43520"
  replay := 16811
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43520."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:43520@RTC43520.2000105263#8.1» : Site where
  address := ⟨"CA:43520@RTC43520.2000105263", 8, 1⟩
  digest := "49ec6605a36b3b3c46b38b61b4c653ad47552882a44f142e2a00bfe90bcadf77"
  locator := "CA:43520@RTC43520.2000105263/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-43520"
  replay := 16811
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43520."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:45153@RTC45153.2001159186#2.3» : Site where
  address := ⟨"CA:45153@RTC45153.2001159186", 2, 3⟩
  digest := "0a008d1c2e7078998fbefd2bdd62880eaceda82d094fb0bdceac3096bb18065e"
  locator := "CA:45153@RTC45153.2001159186/2"
  words := "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the surcharge for which the return is required for any one return."
  message := "Subdivisions (b) and (c) say surcharge. Verify against the fee in subdivision (a)."
  sample := "procedure-ca-45153"
  replay := 17660
  basis := "普通季报按次月 25 日计，逐项核对逾期金额，分别以法条写明的附加额与 §45151 的期间费为上限。电子转账适用 §45160。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45153.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45151.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45160.", "https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45153.html"]
  lemma := "TaxLaw.ReviewProcedure.fee_and_surcharge_bases"
  rule := TaxLaw.ReviewProcedure.penaltyRule

def «CA:45306@RTC45306.198713196#0.6» : Site where
  address := ⟨"CA:45306@RTC45306.198713196", 0, 6⟩
  digest := "4716f56707f001be604f0b5b1c701ce936e86763d00aba402298733f66815575"
  locator := "CA:45306@RTC45306.198713196/0"
  words := "All amounts determined to be due by the board under Article 2 (commencing with Section 45201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-45306"
  replay := 17644
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §45609 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45306.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45201.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45609.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "45306" "45201"

def «CA:45451@RTC45451.2006538633#0.2» : Site where
  address := ⟨"CA:45451@RTC45451.2006538633", 0, 2⟩
  digest := "303181b6c949a5cc1f8e0d17076c866ebe64584fa251a16a8fcaf995559f36f9"
  locator := "CA:45451@RTC45451.2006538633/0"
  words := "(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. A lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify receipt and the later date in the year following the §45151 fee due date."
  sample := "procedure-ca-45451"
  replay := 17210
  basis := "核对机关、到期日和迟报收件日。条文只写次年，收件晚于次年底即可确定，其余报告措辞歧义。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45451.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45351.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45151."]
  lemma := "TaxLaw.ReviewProcedure.unresolved_year_and_later_receipt"
  rule := TaxLaw.ReviewProcedure.lienRule "45451" ["45351"]

def «CA:45501@RTC45501.1996872165#0.3» : Site where
  address := ⟨"CA:45501@RTC45501.1996872165", 0, 3⟩
  digest := "363db9da2e48522f684014fdc918746fd73e6d341c1590a408692fdf6bb246c0"
  locator := "CA:45501@RTC45501.1996872165/0"
  words := "At any time within three years after any person is delinquent in the payment of any amount required to be paid under this part, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any lien and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-45501"
  replay := 16970
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45501."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .threeYears

def «CA:45502@RTC45502.1996872166#0.3» : Site where
  address := ⟨"CA:45502@RTC45502.1996872166", 0, 3⟩
  digest := "2e341b68fa9bc0f67496e3556b4251d2d50563eea713d450541191fb1150f850"
  locator := "CA:45502@RTC45502.1996872166/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, or expenses for services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-45502"
  replay := 16987
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45502."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:45865@RTC45865.2000105271#3.1» : Site where
  address := ⟨"CA:45865@RTC45865.2000105271", 3, 1⟩
  digest := "cb0320f11a9e259a5c6da2dbbf974683ca77e794a8c216c2613d202e84f5eb0c"
  locator := "CA:45865@RTC45865.2000105271/3"
  words := "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-45865"
  replay := 16812
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45865."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:45865@RTC45865.2000105271#8.1» : Site where
  address := ⟨"CA:45865@RTC45865.2000105271", 8, 1⟩
  digest := "cb0320f11a9e259a5c6da2dbbf974683ca77e794a8c216c2613d202e84f5eb0c"
  locator := "CA:45865@RTC45865.2000105271/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-45865"
  replay := 16812
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45865."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:46252@RTC46252.19913006#0.4» : Site where
  address := ⟨"CA:46252@RTC46252.19913006", 0, 4⟩
  digest := "c676b82797cad4c4f60704e3088f3b8d0ba3861293c7bfd00dd94491a486e10c"
  locator := "CA:46252@RTC46252.19913006/0"
  words := "In making a determination, the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."
  message := "Verify the rates and credit and debit periods through the offset date."
  sample := "procedure-ca-46252"
  replay := 17510
  basis := "常规月报油费采用次月 25 日的应付日。按 CDTFA 月份及不足月处理计息，计回以前征收的利息，限制实抵额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46252.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46151.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46253.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46506.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46507.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6591.5.", "https://cdtfa.ca.gov/dataportal/dataset.htm?url=InterestRates"]
  lemma := "TaxLaw.ReviewProcedure.offset_and_denied_interest"
  rule := TaxLaw.ReviewProcedure.oilOffsetRule

def «CA:46255@RTC46255.2024499100#0.1» : Site where
  address := ⟨"CA:46255@RTC46255.2024499100", 0, 1⟩
  digest := "da823030522ea4d3f7074aa1f73d4f5a2004669bbeb6e3f9de3a2aae3b4ee207"
  locator := "CA:46255@RTC46255.2024499100/0"
  words := "Promptly after making its determination, the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-46255"
  replay := 16762
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46255."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .withPenalty

def «CA:46356@RTC46356.19913006#0.6» : Site where
  address := ⟨"CA:46356@RTC46356.19913006", 0, 6⟩
  digest := "a0e8b4b1d6b3d37d567a29747db68b6c4907cd955313fe3570c2f095a243f19c"
  locator := "CA:46356@RTC46356.19913006/0"
  words := "All amounts determined to be due by the board under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-46356"
  replay := 17645
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §46464 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46356.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46201.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46464.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "46356" "46201"

def «CA:46421@RTC46421.19913006#0.2» : Site where
  address := ⟨"CA:46421@RTC46421.19913006", 0, 2⟩
  digest := "5d13215e8e600b66ed91ea2a131e05373d112248652bc1fdbee5b8b78d441bd3"
  locator := "CA:46421@RTC46421.19913006/0"
  words := "(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable lien. The lien shall be subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-46421"
  replay := 17211
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46421.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46301.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "46421" ["46301"]

def «CA:46431@RTC46431.1996872167#0.3» : Site where
  address := ⟨"CA:46431@RTC46431.1996872167", 0, 3⟩
  digest := "29a7129130182e2dfa70c5c46242cb63d13bf87bec66d5a283d3b30083cd9017"
  locator := "CA:46431@RTC46431.1996872167/0"
  words := "At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or the last recording or filing of a notice of lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-46431"
  replay := 16971
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46431."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .threeYears

def «CA:46432@RTC46432.1996872168#0.3» : Site where
  address := ⟨"CA:46432@RTC46432.1996872168", 0, 3⟩
  digest := "daa5901bb9709164dfa88908f7176a13d1cbbbcc0cfe826e294963414ede38b6"
  locator := "CA:46432@RTC46432.1996872168/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-46432"
  replay := 16988
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46432."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:46620@RTC46620.2000105279#3.1» : Site where
  address := ⟨"CA:46620@RTC46620.2000105279", 3, 1⟩
  digest := "cbf53560aaae85943d889610995e04a6123ed109321d2dac0eabc10e87b4dadf"
  locator := "CA:46620@RTC46620.2000105279/3"
  words := "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-46620"
  replay := 16813
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46620."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:46620@RTC46620.2000105279#8.1» : Site where
  address := ⟨"CA:46620@RTC46620.2000105279", 8, 1⟩
  digest := "cbf53560aaae85943d889610995e04a6123ed109321d2dac0eabc10e87b4dadf"
  locator := "CA:46620@RTC46620.2000105279/8"
  words := "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-46620"
  replay := 16813
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46620."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:46628@RTC46628.202247489#19.2» : Site where
  address := ⟨"CA:46628@RTC46628.202247489", 19, 2⟩
  digest := "6116aea4ccef9dcb0fbdcea3677aef9ba2742cd45a1418fc0aabcde1555f1017"
  locator := "CA:46628@RTC46628.202247489/19"
  words := "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Section 40175. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements."
  message := "Scheduled text refers to §40175. Check the operative confidentiality reference."
  sample := "procedure-ca-46628-rtc46628-202247489"
  replay := 17829
  basis := "2028 年版明引 §40175 的电力报告。分别核算公开门槛、商业利益受损禁令及 §46751(c) 对油费报告独立施加的限制。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46628.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40175.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46751."]
  lemma := "TaxLaw.ReviewProcedure.independent_business_secrecy"
  rule := TaxLaw.ReviewProcedure.oilRule

def «CA:50119@RTC50119.1990136655#0.6» : Site where
  address := ⟨"CA:50119@RTC50119.1990136655", 0, 6⟩
  digest := "58e6e66e69019ef3697d34fc9ecc7a2d78a2e699dca733ef3539cdaeddbe0d9f"
  locator := "CA:50119@RTC50119.1990136655/0"
  words := "All amounts determined to be due by the board under Article 2 (commencing with Section 50113) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-50119"
  replay := 17646
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §50138.6 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50119.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50113.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50138.6.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "50119" "50113"

def «CA:50123@RTC50123.1990136660#0.2» : Site where
  address := ⟨"CA:50123@RTC50123.1990136660", 0, 2⟩
  digest := "d1c43d41a66c8c7fcd24a67f59a6dee32371555b8b3316db96e66ab128702c9e"
  locator := "CA:50123@RTC50123.1990136660/0"
  words := "If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount, including interest and penalties, together with any costs in addition to the amount, are a perfected and enforceable state tax lien which is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-50123"
  replay := 17212
  basis := "缺少地下储罐费到期日。通常在季度结束后首月 25 日到期，另行指定的期间与最终核定可填特别日期。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50123.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50109.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50110.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50119."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "50123" []

def «CA:50125@RTC50125.1996872169#0.3» : Site where
  address := ⟨"CA:50125@RTC50125.1996872169", 0, 3⟩
  digest := "254b48b831d7ba8e85db55b8c6f0de4c39d2b05270f204478f8ecc2218061333"
  locator := "CA:50125@RTC50125.1996872169/0"
  words := "At any time within three years after any person is delinquent in the payment of any amount required to be paid under this part, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any lien and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and has the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-50125"
  replay := 16972
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50125."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .threeYears

def «CA:50126@RTC50126.1996872170#0.3» : Site where
  address := ⟨"CA:50126@RTC50126.1996872170", 0, 3⟩
  digest := "0e07d35846fd9c9abd9b4acc2ad8d5cc0998cc8be7bc104d0c1d59b641c7a465"
  locator := "CA:50126@RTC50126.1996872170/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, or expenses for services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-50126"
  replay := 16989
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50126."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:50156.9@RTC50156.9.2000105287#3.1» : Site where
  address := ⟨"CA:50156.9@RTC50156.9.2000105287", 3, 1⟩
  digest := "cce336eb98cc0e0f638baea8fdd022642de0ce61d43ac754abc93964fc9ed582"
  locator := "CA:50156.9@RTC50156.9.2000105287/3"
  words := "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-50156-9"
  replay := 16814
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50156.9."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:50156.9@RTC50156.9.2000105287#8.1» : Site where
  address := ⟨"CA:50156.9@RTC50156.9.2000105287", 8, 1⟩
  digest := "cce336eb98cc0e0f638baea8fdd022642de0ce61d43ac754abc93964fc9ed582"
  locator := "CA:50156.9@RTC50156.9.2000105287/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-50156-9"
  replay := 16814
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50156.9."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:55086@RTC55086.19924071#0.6» : Site where
  address := ⟨"CA:55086@RTC55086.19924071", 0, 6⟩
  digest := "5fee82483d060d225aea9835fa59b155230fd9337787d52f9083794690aceb18"
  locator := "CA:55086@RTC55086.19924071/0"
  words := "All amounts determined to be due by the board under Article 2 (commencing with Section 55061) are due and payable at the time they become final, and if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-55086"
  replay := 17647
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §55209 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55086.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55061.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55209.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "55086" "55061"

def «CA:55141@RTC55141.19924071#0.2» : Site where
  address := ⟨"CA:55141@RTC55141.19924071", 0, 2⟩
  digest := "9989ec274811c200c52b56cc97f8ea32c7214fd6a059f51b034ea9c0f958e90d"
  locator := "CA:55141@RTC55141.19924071/0"
  words := "(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-55141"
  replay := 17213
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55141.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55101.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "55141" ["55101"]

def «CA:55161@RTC55161.2022474102#0.3» : Site where
  address := ⟨"CA:55161@RTC55161.2022474102", 0, 3⟩
  digest := "06f2b40103d207d18037e1a51bdc8cb6c8d8224bbe982bc59c3513e40053f3bd"
  locator := "CA:55161@RTC55161.2022474102/0"
  words := "At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the department, or its authorized representative, may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal, or the Department of the California Highway Patrol, and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-55161"
  replay := 16973
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55161."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .fee

def «CA:55162@RTC55162.2022474103#0.3» : Site where
  address := ⟨"CA:55162@RTC55162.2022474103", 0, 3⟩
  digest := "753d8351b6432ef207582e8969cb5a213732acb0f952c76833deafba3e17b1f5"
  locator := "CA:55162@RTC55162.2022474103/0"
  words := "The department may pay or advance to the sheriff, marshal, or Department of the California Highway Patrol the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to writ of execution. The department, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-55162"
  replay := 16990
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55162."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .department .discretionaryAdvance true

def «CA:55205@RTC55205.2022474104#1.1» : Site where
  address := ⟨"CA:55205@RTC55205.2022474104", 1, 1⟩
  digest := "55262bc2be2a1c3420cdb07a7b6c518d4b7b582dec64acc476df5b0b61eda05e"
  locator := "CA:55205@RTC55205.2022474104/1"
  words := "(b) The amount required to be withheld is the lesser of the following:"
  message := "This amount covers assets at service. Verify expiry before adding later payments under §55205."
  sample := "procedure-ca-55205"
  replay := 17335
  basis := "核算送达时的财产、此后各笔到期给付以及撤销和清偿的截点。欠缺有效到期日时给出上下界。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55205.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=177"]
  lemma := "TaxLaw.ReviewProcedure.notice_and_open_levy_bounds"
  rule := TaxLaw.ReviewProcedure.levyRule

def «CA:55330@RTC55330.2000105295#3.1» : Site where
  address := ⟨"CA:55330@RTC55330.2000105295", 3, 1⟩
  digest := "30cd4f09710110ea3e12099d130ec99b5589f1bc7acdd562dacbd3fae8166961"
  locator := "CA:55330@RTC55330.2000105295/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-55330"
  replay := 16815
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55330."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:55330@RTC55330.2000105295#8.1» : Site where
  address := ⟨"CA:55330@RTC55330.2000105295", 8, 1⟩
  digest := "30cd4f09710110ea3e12099d130ec99b5589f1bc7acdd562dacbd3fae8166961"
  locator := "CA:55330@RTC55330.2000105295/8"
  words := "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-55330"
  replay := 16815
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55330."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:5831@RTC5831.200277541#0.3» : Site where
  address := ⟨"CA:5831@RTC5831.200277541", 0, 3⟩
  digest := "fb0d2410e9e040388bda0143d5ba6230d56c04a23223e21a360ee4474bd20812"
  locator := "CA:5831@RTC5831.200277541/0"
  words := "(a) Except as provided in subdivisions (e) and (f), the assessor shall, upon or prior to completion of the local roll, notify each assessee whose manufactured home’s taxable value has increased of the taxable value of that manufactured home as it shall appear on the completed local roll."
  message := "Verify timely notice."
  sample := "procedure-ca-5831"
  replay := 18587
  basis := "比较新旧应税值，排除法定例外，独立核对造册日、告知金额与异议途径、送达方式。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5831.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=1607.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5813."]
  lemma := "TaxLaw.ReviewProcedure.independent_notice_defects"
  rule := TaxLaw.ReviewProcedure.homeNoticeRule

def «CA:5831@RTC5831.200277541#1.1» : Site where
  address := ⟨"CA:5831@RTC5831.200277541", 1, 1⟩
  digest := "fb0d2410e9e040388bda0143d5ba6230d56c04a23223e21a360ee4474bd20812"
  locator := "CA:5831@RTC5831.200277541/1"
  words := "(b) The information given by the assessor to the assessee pursuant to subdivision (a) shall include a notification of hearings by the county board of equalization or assessment appeals board, which shall include the period during which assessment protests will be accepted and the place where they may be filed. The information shall also include an explanation of the stipulation procedure set forth in Section 1607 and the manner in which the assessee may request use of this procedure."
  message := "Incomplete assessment information."
  sample := "procedure-ca-5831"
  replay := 18587
  basis := "比较新旧应税值，排除法定例外，独立核对造册日、告知金额与异议途径、送达方式。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5831.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=1607.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5813."]
  lemma := "TaxLaw.ReviewProcedure.independent_notice_defects"
  rule := TaxLaw.ReviewProcedure.homeNoticeRule

def «CA:5831@RTC5831.200277541#2.1» : Site where
  address := ⟨"CA:5831@RTC5831.200277541", 2, 1⟩
  digest := "fb0d2410e9e040388bda0143d5ba6230d56c04a23223e21a360ee4474bd20812"
  locator := "CA:5831@RTC5831.200277541/2"
  words := "(c) The information shall be furnished by the assessor to the assessee personally or by regular United States mail directed to him or her at the latest address known to the assessor."
  message := "Verify delivery."
  sample := "procedure-ca-5831"
  replay := 18587
  basis := "比较新旧应税值，排除法定例外，独立核对造册日、告知金额与异议途径、送达方式。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5831.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=1607.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5813."]
  lemma := "TaxLaw.ReviewProcedure.independent_notice_defects"
  rule := TaxLaw.ReviewProcedure.homeNoticeRule

def «CA:60304@RTC60304.199491217#0.1» : Site where
  address := ⟨"CA:60304@RTC60304.199491217", 0, 1⟩
  digest := "866b2ded89616b038fea0cf0ca5ce16d7c7cfdd7e784c1bf39752e00fbd441b1"
  locator := "CA:60304@RTC60304.199491217/0"
  words := "Promptly after making its determination, the board shall give to the delinquent person written notice of the estimate, including tax, interest, and penalty. The notice shall be given in the manner prescribed in Section 60311 for giving notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-60304"
  replay := 16764
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺利息。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60304.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60311."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .diesel

def «CA:60355@RTC60355.199491217#0.6» : Site where
  address := ⟨"CA:60355@RTC60355.199491217", 0, 6⟩
  digest := "951d4607f0dc064f8c4b795613e6beb8239a7b448169f06def6f33c4e31361e4"
  locator := "CA:60355@RTC60355.199491217/0"
  words := "All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payment shall be made in the form of a remittance payable to the board and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the person for that purpose."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-60355"
  replay := 17648
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §60493 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60355.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60310.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60493.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "60355" "60310"

def «CA:60445@RTC60445.199491217#0.2» : Site where
  address := ⟨"CA:60445@RTC60445.199491217", 0, 2⟩
  digest := "c49898766d0f1b9458336eddf8c89b7d66959cfef39a7eed4d676562ba7748d8"
  locator := "CA:60445@RTC60445.199491217/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. That lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-60445"
  replay := 17214
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60445.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60330.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "60445" ["60330"]

def «CA:60452@RTC60452.1996872174#0.3» : Site where
  address := ⟨"CA:60452@RTC60452.1996872174", 0, 3⟩
  digest := "39ef05783fbb846fbb005e8e4877ecd690635666f6d27170300dfab7f94e152f"
  locator := "CA:60452@RTC60452.1996872174/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-60452"
  replay := 16991
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60452."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:60630@RTC60630.20001052103#3.1» : Site where
  address := ⟨"CA:60630@RTC60630.20001052103", 3, 1⟩
  digest := "7921744163ceb5b888a8f328e210c1481dca7327615509b998c3d720e4c2f092"
  locator := "CA:60630@RTC60630.20001052103/3"
  words := "(3) The board decides that the taxpayer shall be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-60630"
  replay := 16816
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60630."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:60630@RTC60630.20001052103#8.1» : Site where
  address := ⟨"CA:60630@RTC60630.20001052103", 8, 1⟩
  digest := "7921744163ceb5b888a8f328e210c1481dca7327615509b998c3d720e4c2f092"
  locator := "CA:60630@RTC60630.20001052103/8"
  words := "(d) The board’s proposed award under this section shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-60630"
  replay := 16816
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60630."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:60701@RTC60701.199491217#5.2» : Site where
  address := ⟨"CA:60701@RTC60701.199491217", 5, 2⟩
  digest := "d8c88dd3ea216fe858d38ebac2eca6bcec11b3540b33446f5a26dbc6bb819de8"
  locator := "CA:60701@RTC60701.199491217/5"
  words := "Each shipment illegally diverted or illegally returned constitutes a separate offense. The unit of each shipment is the cargo of one vessel, one railroad car load, one automobile truck load, one truck and trailer load, one drum, one case, or one can."
  message := "Determine the statutory shipment unit. This entry was omitted from the enumerated count."
  sample := "procedure-ca-60701"
  replay := 18393
  basis := "凭货运记录逐个核对列举的运输单位。桶数不自动折算成卡车或容器件数，另见 §60702 的单位范围。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60701.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60702."]
  lemma := "TaxLaw.ReviewProcedure.quantity_and_shipments"
  rule := TaxLaw.ReviewProcedure.dieselRule

def «CA:61000@RTC61000.20193842#21.0» : Site where
  address := ⟨"CA:61000@RTC61000.20193842", 21, 0⟩
  digest := "39ba0dd368ce52895c0931d15d52cfc8176d286422384e08183da5370298e472"
  locator := "CA:61000@RTC61000.20193842/21"
  words := "(k) “Premium assistance” means the amount of credit allowable under Section 36B of the Internal Revenue Code of 1986 and any premium assistance subsidies administered pursuant to Title 25 (commencing with Section 100800) of the Government Code."
  message := "Use net required premium after all applicable premium assistance"
  sample := "credits-ca-61000"
  replay := 13592
  basis := "2025 年仅可在个人市场投保。以全年购买交易所合格计划为假设，把 §36B 和 Title 25 补助从当地最低铜级保费中扣除，检验 7.28% 界限。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61000.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61020.", "https://uscode.house.gov/us/usc/t42/s18021/", "https://www.ftb.ca.gov/forms/2025/2025-3853-instructions.pdf"]
  lemma := "TaxLaw.HealthEvidence.subsidy_boundary"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.premium) (TaxLaw.HealthEvidence.bronze)

def «CA:61000@RTC61000.20193842#22.0» : Site where
  address := ⟨"CA:61000@RTC61000.20193842", 22, 0⟩
  digest := "39ba0dd368ce52895c0931d15d52cfc8176d286422384e08183da5370298e472"
  locator := "CA:61000@RTC61000.20193842/22"
  words := "(l) “Qualified health plan” has the same meaning as defined in Section 1301 of the federal Patient Protection and Affordable Care Act (Public Law 111-148), as amended by the federal Health Care and Education Reconciliation Act of 2010 (Public Law 111-152)."
  message := "Use net required premium after all applicable premium assistance"
  sample := "credits-ca-61000"
  replay := 13592
  basis := "2025 年仅可在个人市场投保。以全年购买交易所合格计划为假设，把 §36B 和 Title 25 补助从当地最低铜级保费中扣除，检验 7.28% 界限。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61000.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61020.", "https://uscode.house.gov/us/usc/t42/s18021/", "https://www.ftb.ca.gov/forms/2025/2025-3853-instructions.pdf"]
  lemma := "TaxLaw.HealthEvidence.subsidy_boundary"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.premium) (TaxLaw.HealthEvidence.bronze)

def «CA:61005@RTC61005.20193842#6.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 6, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/6"
  words := "(c) Except as provided in subdivision (d), an applicable entity shall make a return that complies with all of the following:"
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61005@RTC61005.20193842#7.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 7, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/7"
  words := "(1) Is in the form as the Franchise Tax Board prescribes."
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61005@RTC61005.20193842#8.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 8, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/8"
  words := "(2) Contains the name, address, and taxpayer identification number of the applicable individual and the name and taxpayer identification number of each other individual who receives coverage under the policy."
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61005@RTC61005.20193842#9.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 9, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/9"
  words := "(3) Contains the dates during which the individuals specified in paragraph (2) were covered under minimum essential coverage during the calendar year."
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61005@RTC61005.20193842#10.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 10, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/10"
  words := "(4) Contains any other information as the Franchise Tax Board may require."
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61005@RTC61005.20193842#11.0» : Site where
  address := ⟨"CA:61005@RTC61005.20193842", 11, 0⟩
  digest := "c7eeb0221b80f31c672776f3fb6c0a1ee6cf9ab3892a016fa431c6bb4e4c4c83"
  locator := "CA:61005@RTC61005.20193842/11"
  words := "(d) Notwithstanding the requirements of subdivision (c), a return complies with the requirements of this section if it is in the form of, and includes the information contained in, a return described in Section 6055 of the Internal Revenue Code of 1986, as that section is in effect on December 15, 2017."
  message := "Identify covered persons and dates or supply the 2017 section 6055 equivalent"
  sample := "credits-ca-61005"
  replay := 13593
  basis := "只用资料齐全与否的标志。逐位核对受保人、保障期间和雇主资料，允许法定州表或 2017 年联邦等价表，另核验承保人代报。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61005.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6055&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i109495b--2017.pdf"]
  lemma := "TaxLaw.HealthEvidence.content_alternatives"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.contents) (TaxLaw.HealthEvidence.familyReport)

def «CA:61023@RTC61023.20193842#4.0» : Site where
  address := ⟨"CA:61023@RTC61023.20193842", 4, 0⟩
  digest := "b62186da9c97889ea8b47a9f355b3e1d3e02a5ee8173be76bf3c7bff9df71d23"
  locator := "CA:61023@RTC61023.20193842/4"
  words := "(d) The Franchise Tax Board may prescribe rules for the collection of the penalty imposed by this section in cases where continuous periods include months in more than one taxable year."
  message := "Confirm prior-year breaks and first qualifying short gap"
  sample := "credits-ca-61023"
  replay := 13597
  basis := "按 §61023(a)–(c) 使用跨年连续月份。三个月以内仅第一段可免罚。若相邻年的未知月份会改变结果则列出缺项。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=61023.", "https://www.ftb.ca.gov/forms/2025/2025-3853-instructions.pdf"]
  lemma := "TaxLaw.HealthEvidence.three_across_years"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HealthEvidence.gap) (TaxLaw.HealthEvidence.crossing)

def «CA:6248@RTC6248.202610362#12.2» : Site where
  address := ⟨"CA:6248@RTC6248.202610362", 12, 2⟩
  digest := "8c88fbfae3284183cf37faecbd45b562b682a25c23605a9a0b570304ed48e849"
  locator := "CA:6248@RTC6248.202610362/12"
  words := "(b) This presumption may be controverted by documentary evidence that the vehicle, vessel, or aircraft was purchased for use outside of this state during the first 12 months of ownership. This evidence may include, but is not limited to, evidence of registration of that vehicle, vessel, or aircraft, with the proper authority, outside of this state."
  message := "Await determination on evidence."
  sample := "procedure-ca-6248"
  replay := 18682
  basis := "按修车单和出入州日期核对 30 天修理用途，州外登记另作购入意图证据。原例缺主管机关采纳结果。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6248.", "https://cdtfa.ca.gov/lawguides/vol1/sutr/1620.html", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6249."]
  lemma := "TaxLaw.ReviewProcedure.proof_of_repair_and_intent"
  rule := TaxLaw.ReviewProcedure.repairRule

def «CA:6565@RTC6565.194136#0.6» : Site where
  address := ⟨"CA:6565@RTC6565.194136", 0, 6⟩
  digest := "a3a9eaa2f5d3108e9471a701c4c9e61878c43ce1875e626080f016b02ef74255"
  locator := "CA:6565@RTC6565.194136/0"
  words := "All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 per cent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-6565"
  replay := 17651
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §6832 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6565.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6481.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6832.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "6565" "6481"

def «CA:6757@RTC6757.19949037#0.2» : Site where
  address := ⟨"CA:6757@RTC6757.19949037", 0, 2⟩
  digest := "4aad0c68340ae521763e845f2a6337b712fda122719eb0cee48de0591e29f759"
  locator := "CA:6757@RTC6757.19949037/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. The lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-6757"
  replay := 17217
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6757.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6536.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "6757" ["6536"]

def «CA:6776@RTC6776.1998931446#0.7» : Site where
  address := ⟨"CA:6776@RTC6776.1998931446", 0, 7⟩
  digest := "014fd05f1b3c9f786e31823a95fe9a26822642038dbc4deb4acbfa789ec5ffe8"
  locator := "CA:6776@RTC6776.1998931446/0"
  words := "At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 6738 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff, marshal, or the Department of the California Highway Patrol and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution and shall be levied within five working days following receipt of the warrant."
  message := "Check receipt, state holidays, levy date and compliance with the five-working-day limit."
  sample := "procedure-ca-6776"
  replay := 16975
  basis := "原例无收件日。核准签发及收件后，按周末、给定公休日计算五个工作日，并判定执行日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6776.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6738."]
  lemma := "TaxLaw.ReviewProcedure.fifth_working_day"
  rule := TaxLaw.ReviewProcedure.warrantRule .sales

def «CA:6777@RTC6777.1998931447#0.3» : Site where
  address := ⟨"CA:6777@RTC6777.1998931447", 0, 3⟩
  digest := "a53014e5bef27ec84413407d11cc39b19c8eed34f923256925188eb1b85433b4"
  locator := "CA:6777@RTC6777.1998931447/0"
  words := "The board may pay or advance to the sheriff, marshal, or the Department of the California Highway Patrol, the same fees, commissions, and expenses for services as are provided by law for similar services rendered pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-6777"
  replay := 16992
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6777."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance true

def «CA:7204.2@RTC7204.2.19928025#50.1» : Site where
  address := ⟨"CA:7204.2@RTC7204.2.19928025", 50, 1⟩
  digest := "e5cb84cc0f03c23f1e6595ffaddbd2c0c5f094b0c6f17c6f9b796aa27cb84698"
  locator := "CA:7204.2@RTC7204.2.19928025/50"
  words := "(7) Refunds of transaction taxes attributable to the Aerospace decision shall be allocated based on the following calculation: T=T*X."
  message := "Resolve coverage, plan, allocation totals and legal basis."
  sample := "income-ca-7204-2"
  replay := 11533
  basis := "原例是地方税，地区退款式不适用。地区输入下分别处理自行计提和实付。明确列出 T=T×X 原文符号重用与按金额解释的结果。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7204.2.", "https://cdtfa.ca.gov/lawguides/vol1/ulsutl/7204-2.html"]
  lemma := "TaxLaw.CaliforniaEvidence.district_scope"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CaliforniaEvidence.aerospace) (TaxLaw.CaliforniaEvidence.localClaim)

def «CA:7277@RTC7277.199310602#10.2» : Site where
  address := ⟨"CA:7277@RTC7277.199310602", 10, 2⟩
  digest := "d2dca1007a899cee59fd2617483a48cba85d4c907190451973da0243c96036f0"
  locator := "CA:7277@RTC7277.199310602/10"
  words := "(d) Interest shall be paid on the refunds provided by this chapter pursuant to Section 6907."
  message := "Reconcile payment tranches and §6907 interest periods and rates."
  sample := "procedure-ca-7277"
  replay := 18072
  basis := "核对购入证明、索赔与分笔支付日期及金额，对照半年利率和免息规定并计回原征利息。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7277.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6907.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6908.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6591.5.", "https://cdtfa.ca.gov/dataportal/dataset.htm?url=InterestRates"]
  lemma := "TaxLaw.ReviewProcedure.district_payment_reconciliation"
  rule := TaxLaw.ReviewProcedure.districtRule

def «CA:7713@RTC7713.2000105312#0.6» : Site where
  address := ⟨"CA:7713@RTC7713.2000105312", 0, 6⟩
  digest := "812add7f7c7d097dcd5fce46d796bc3734503b52a1e7aea161a6b2ae857bf68e"
  locator := "CA:7713@RTC7713.2000105312/0"
  words := "All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payments shall be made in the form of a remittance payable to the Controller and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the supplier for that purpose."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-7713"
  replay := 17649
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。核验向 Controller 付款及向 board 提交通知副本。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7713.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7670.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "7713" "7670"

def «CA:7872@RTC7872.198060023#0.2» : Site where
  address := ⟨"CA:7872@RTC7872.198060023", 0, 2⟩
  digest := "291bd19971f101cfe0920cca678cb144dc215c85255dddedae2ee9491608e7d5"
  locator := "CA:7872@RTC7872.198060023/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-7872"
  replay := 17215
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7872.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7698.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "7872" ["7698"]

def «CA:7882@RTC7882.1996872143#0.3» : Site where
  address := ⟨"CA:7882@RTC7882.1996872143", 0, 3⟩
  digest := "af9a14e328bb040f6582de90d68f63e192b6cefa07138a35f39b08d119b005a3"
  locator := "CA:7882@RTC7882.1996872143/0"
  words := "The warrant shall be directed to any sheriff or marshal and shall have the same force and effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same force and effect as a levy of and sale pursuant to a writ of execution."
  message := "Verify authority, the collection period and the officer to whom the warrant is directed."
  sample := "procedure-ca-7882"
  replay := 16977
  basis := "核验签发机关、执行官和催收期限。FTB 自有税债另按 §19255 的关联税年、停计期间和诉讼计算。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7882.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7881."]
  lemma := "TaxLaw.ReviewProcedure.agency_and_collection_clock"
  rule := TaxLaw.ReviewProcedure.warrantRule .motorFuel

def «CA:7883@RTC7883.1996872144#0.3» : Site where
  address := ⟨"CA:7883@RTC7883.1996872144", 0, 3⟩
  digest := "bd9c15592dde56f70c20f523c1d789b26e604cae65454461781bb45eb1c5ef48"
  locator := "CA:7883@RTC7883.1996872144/0"
  words := "The Controller may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The Controller, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-7883"
  replay := 16993
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7883."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .controller .discretionaryAdvance false

def «CA:8269@RTC8269.2000105211#3.1» : Site where
  address := ⟨"CA:8269@RTC8269.2000105211", 3, 1⟩
  digest := "b10676ca4c2b192f440ec76387917e8affa4aceeb2a85a22e1b331b43834711c"
  locator := "CA:8269@RTC8269.2000105211/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-8269"
  replay := 16806
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8269."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:8269@RTC8269.2000105211#8.1» : Site where
  address := ⟨"CA:8269@RTC8269.2000105211", 8, 1⟩
  digest := "b10676ca4c2b192f440ec76387917e8affa4aceeb2a85a22e1b331b43834711c"
  locator := "CA:8269@RTC8269.2000105211/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-8269"
  replay := 16806
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8269."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:8651.7@RTC8651.7.20201175#2.5» : Site where
  address := ⟨"CA:8651.7@RTC8651.7.20201175", 2, 5⟩
  digest := "6e5cd77e7da57f6cf3ae97d63615e0ecec205b81e34aa845d6a85b71cbde77c6"
  locator := "CA:8651.7@RTC8651.7.20201175/2"
  words := "(b) The annual flat rate fuel tax described in subdivision (a) shall be an annual tax. The annual period shall be that period from the end of the month in which the tax was paid to the end of the month prior in the following calendar year. When an owner or operator elects to pay the annual flat rate fuel tax on more than one vehicle, the owner or operator may request that the department prorate the tax due on a vehicle added during the annual period, so that all vehicles have the same annual period. In the year a vehicle is added, the annual flat rate fuel tax for that vehicle shall be calculated by dividing the fee set forth in subdivision (a) by 12 and multiplying the resulting amount by the number of months remaining before the beginning of the next annual period."
  message := "The statute starts at month-end. Check the assigned dates for payment-month use under Publication 12."
  sample := "procedure-ca-8651-7"
  replay := 18410
  basis := "同时计算法定月末和 CDTFA 所列到期月份的首日，核对补车按月费额与车辆贴标，标出有分歧的使用日期。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8651.7.", "https://cdtfa.ca.gov/formspubs/pub12/users.htm"]
  lemma := "TaxLaw.ReviewProcedure.added_vehicle_boundary"
  rule := TaxLaw.ReviewProcedure.decalRule

def «CA:8805@RTC8805.202449926#0.1» : Site where
  address := ⟨"CA:8805@RTC8805.202449926", 0, 1⟩
  digest := "cce7a908fcd0f97d0b3b3aae427b78ba1d26d3562e0f0eea2dda298742444578"
  locator := "CA:8805@RTC8805.202449926/0"
  words := "Promptly after making its determination the department shall give to the user written notice of its estimate and determination, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
  message := "Correct timing, recipient, content, or form and service of notice."
  sample := "procedure-ca-8805"
  replay := 16763
  basis := "列出漏项，并核验书面通知、收件人、时机与欠税通知的送达方式。原例缺核定。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8805."]
  lemma := "TaxLaw.ReviewProcedure.notices_need_different_contents"
  rule := TaxLaw.ReviewProcedure.estimateRule .estimateAndDecision

def «CA:8854@RTC8854.19547#0.6» : Site where
  address := ⟨"CA:8854@RTC8854.19547", 0, 6⟩
  digest := "92c7e8c57f469aee643870954e04d40438b418d90c8ab2e41660b3337d1e263a"
  locator := "CA:8854@RTC8854.19547/0"
  words := "All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
  message := "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."
  sample := "procedure-ca-8854"
  replay := 17650
  basis := "分配到期日前已入账的税本、利息及罚款，分别计算条文字面与 CDTFA 手册的罚款。另按 §9033 的 45 日期限、分期履行情况及欺诈例外判定免罚。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8854.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8776.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=243", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9033.", "https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=329"]
  lemma := "TaxLaw.ReviewProcedure.determination_and_unpaid"
  rule := TaxLaw.ReviewProcedure.finalityRule "8854" "8776"

def «CA:8996@RTC8996.198060028#0.2» : Site where
  address := ⟨"CA:8996@RTC8996.198060028", 0, 2⟩
  digest := "860a8bdfc3c48e64b9eb4f43373456d3982591c7e7c85845600d834f1c2ab4dd"
  locator := "CA:8996@RTC8996.198060028/0"
  words := "(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."
  message := "Verify the filing, receipt, due date, record or assessment dates and authority."
  sample := "procedure-ca-8996"
  replay := 17216
  basis := "按本税种核对收件机关、申报、急征或最终核定日期。原收入税记录不能建立该留置权，自动停止程序另行判断。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8996.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8826.", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title11-section362&num=0&edition=prelim", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=7150."]
  lemma := "TaxLaw.ReviewProcedure.lien_collector_and_fee_dates"
  rule := TaxLaw.ReviewProcedure.lienRule "8996" ["8826"]

def «CA:9002@RTC9002.1996872146#0.3» : Site where
  address := ⟨"CA:9002@RTC9002.1996872146", 0, 3⟩
  digest := "df47f9e992c46d7b6a45277868b6ab7bc261207593e11f189e06bc09fa52cd13"
  locator := "CA:9002@RTC9002.1996872146/0"
  words := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
  message := "Obtain approval for the excluded newspaper fees."
  sample := "procedure-ca-9002"
  replay := 16994
  basis := "核验执行官、预支或办毕付款规定与报纸刊登费批准机关。原例只有法院批准。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9002."]
  lemma := "TaxLaw.ReviewProcedure.agency_approval_and_service"
  rule := TaxLaw.ReviewProcedure.publicationRule .board .discretionaryAdvance false

def «CA:9269@RTC9269.2000105219#3.1» : Site where
  address := ⟨"CA:9269@RTC9269.2000105219", 3, 1⟩
  digest := "78811259a7d89df8ce42da3806f58949a4c798661f8a106a5ed6afb284c40fc6"
  locator := "CA:9269@RTC9269.2000105219/3"
  words := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
  message := "Proposed award exceeds the supported reasonable expenses."
  sample := "procedure-ca-9269"
  replay := 16807
  basis := "合并适用争点、起算日、合理与实际支出上限。原提议超额。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9269."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:9269@RTC9269.2000105219#8.1» : Site where
  address := ⟨"CA:9269@RTC9269.2000105219", 8, 1⟩
  digest := "78811259a7d89df8ce42da3806f58949a4c798661f8a106a5ed6afb284c40fc6"
  locator := "CA:9269@RTC9269.2000105219/8"
  words := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
  message := "Confirm or complete the ten days of public availability."
  sample := "procedure-ca-9269"
  replay := 16807
  basis := "公开提议至生效至少十日。原例相隔九日。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9269."]
  lemma := "TaxLaw.ReviewProcedure.amount_clock_and_public_record"
  rule := TaxLaw.ReviewProcedure.hearingRule false false

def «CA:97.71@RTC97.71.20046107#3.1» : Site where
  address := ⟨"CA:97.71@RTC97.71.20046107", 3, 1⟩
  digest := "b8620fc721fb8cd921d99723c5d79b2c6eee3e6a1298507f241ae411700a41d3"
  locator := "CA:97.71@RTC97.71.20046107/3"
  words := "(2) The total amount of reductions for all counties and cities and counties determined pursuant to this subdivision is three hundred fifty million dollars ($350,000,000) for the 2004–05 fiscal year and that same amount for the 2005–06 fiscal year."
  message := "Listed county amounts sum to two dollars above aggregate. Check Controller schedule."
  sample := "corporate-ca-97-71"
  replay := 16281
  basis := "州法仅列 2004–05、2005–06 两个财政年度。逐县照表列数，普通城市另按三项权重和替代付款计算。58 县之和为 350,000,002 美元，与指定总额相差 2 美元，保留总账冲突。"
  sources := ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.71."]
  lemma := "TaxLaw.ReviewCorporate.uniform_total_cannot_match_counties"
  rule := TaxLaw.ReviewCorporate.distributionAudit

def «US:1037#1.0» : Site where
  address := ⟨"US:1037", 1, 0⟩
  digest := "25536062fea36b6ac8bbf07f41551234a086aa13ae2fbef2cadc50cc78a21bf9"
  locator := "US:1037/b/1"
  words := "In any case in which gain has been realized but not recognized because of the provisions of subsection (a) (or so much of section 1031(b) as relates to subsection (a) of this section), to the extent such gain is later recognized by reason of a disposition or redemption of an obligation received in an exchange subject to such provisions, the first sentence of section 1271(c)(2) 1 1 See References in Text note below. shall apply to such gain as though the obligation disposed of or redeemed were the obligation surrendered to the Government in the exchange rather than the obligation actually disposed of or redeemed. For purposes of this paragraph and subpart A of part V of subchapter P, if the obligation surrendered in the exchange is a nontransferable obligation described in subsection (a) or (c) of section 454—"
  message := "Resolve the former §1271(c)(2) reference before classifying gain at redemption."
  sample := "income-us-1037"
  replay := 11121
  basis := "按发生在旧国债的折价和先前已作为普通所得的收益计算。2014 年重述旧规则，2018 年删除的适用日是 1982 年 7 月 2 日发行，保留旧法及先前计入事实。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1037&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1271&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/PLAW-113publ295/html/PLAW-113publ295.htm", "https://www.govinfo.gov/content/pkg/PLAW-115publ141/html/PLAW-115publ141.htm", "https://www.govinfo.gov/content/pkg/CFR-2024-title26-vol13/pdf/CFR-2024-title26-vol13-sec1-1037-1.pdf"]
  lemma := "TaxLaw.ValuationEvidence.transition_cutoff"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ValuationEvidence.exchanged) (TaxLaw.ValuationEvidence.oldBond)

def «US:139L#28.1» : Site where
  address := ⟨"US:139L", 28, 1⟩
  digest := "d34764a763c863364188b852dac2d74f3543dc41563b6b37f60858e6755548df"
  locator := "US:139L/d/4"
  words := "by substituting “25 percent of the amount of such indebtedness” for “the amount of such indebtedness” in subsection (b)(6)(A)(a)(ii) 1 1 So in original. Probably should be “(b)(6)(A)(ii)”. thereof."
  message := "Resolve printed §265(b)(6)(A)(a)(ii) reference."
  sample := "income-us-139l"
  replay := 11347
  basis := "OLRC 指出多印一个 (a)。以 §265(b)(6)(A)(ii) 为编辑建议，计算直接否认利息和剩余税基。证明债额足够时两种扣减均归零。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section139L&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section265&num=0&edition=prelim", "https://uscode.house.gov/us/usc/119-120/t26/s139L/"]
  lemma := "TaxLaw.ValuationEvidence.debt_covers_basis"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ValuationEvidence.carrying) (⟨⟨true,3200,800000,800000,false⟩,true,true⟩)

def «US:1446#9.0» : Site where
  address := ⟨"US:1446", 9, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/c/1"
  words := "Paragraph (1) of section 703(a) shall not apply."
  message := "Include separately stated ECTI and depletion, exclude nonforeign shares"
  sample := "credits-us-1446"
  replay := 13567
  basis := "以 2025 年单名外籍合伙人应分的普通和分列项目、成本耗竭及许可减项重建 ECTI。原例的税额可复算，单一活动的 1,000 美元测试先于次级减项。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/instructions/i8804", "https://www.irs.gov/instructions/i8804c"]
  lemma := "TaxLaw.PartnershipEvidence.reduces_to_partner_worksheet"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.allocation) (TaxLaw.PartnershipEvidence.income)

def «US:1446#10.0» : Site where
  address := ⟨"US:1446", 10, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/c/2"
  words := "The partnership shall be allowed a deduction for depletion with respect to oil and gas wells but the amount of such deduction shall be determined without regard to sections 613 and 613A."
  message := "Include separately stated ECTI and depletion, exclude nonforeign shares"
  sample := "credits-us-1446"
  replay := 13567
  basis := "以 2025 年单名外籍合伙人应分的普通和分列项目、成本耗竭及许可减项重建 ECTI。原例的税额可复算，单一活动的 1,000 美元测试先于次级减项。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/instructions/i8804", "https://www.irs.gov/instructions/i8804c"]
  lemma := "TaxLaw.PartnershipEvidence.reduces_to_partner_worksheet"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.allocation) (TaxLaw.PartnershipEvidence.income)

def «US:1446#11.0» : Site where
  address := ⟨"US:1446", 11, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/c/3"
  words := "There shall not be taken into account any item of income, gain, loss, or deduction to the extent allocable under section 704 to any partner who is not a foreign partner."
  message := "Include separately stated ECTI and depletion, exclude nonforeign shares"
  sample := "credits-us-1446"
  replay := 13567
  basis := "以 2025 年单名外籍合伙人应分的普通和分列项目、成本耗竭及许可减项重建 ECTI。原例的税额可复算，单一活动的 1,000 美元测试先于次级减项。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/instructions/i8804", "https://www.irs.gov/instructions/i8804c"]
  lemma := "TaxLaw.PartnershipEvidence.reduces_to_partner_worksheet"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.allocation) (TaxLaw.PartnershipEvidence.income)

def «US:1446#26.0» : Site where
  address := ⟨"US:1446", 26, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/f/6"
  words := "The Secretary shall prescribe such regulations or other guidance as may be necessary to carry out the purposes of this subsection, including regulations providing for exceptions from the provisions of this subsection."
  message := "Check publicly traded partnership and regulatory reductions"
  sample := "credits-us-1446"
  replay := 13567
  basis := "另用公开交易权益转让例子，检验经纪人 10% 预扣和有凭据的豁免。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/publications/p515"]
  lemma := "TaxLaw.PartnershipEvidence.ptp_exceptions"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.traded) (⟨true,false,.brokerTransfer 2000000 false false false false⟩)

def «US:1446#27.0» : Site where
  address := ⟨"US:1446", 27, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/g"
  words := "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section, including—"
  message := "Check publicly traded partnership and regulatory reductions"
  sample := "credits-us-1446"
  replay := 13567
  basis := "另用公开交易合伙企业的应税分配例子，按合伙人身份选税率，排除视为公司的企业。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/publications/p515"]
  lemma := "TaxLaw.PartnershipEvidence.ptp_exceptions"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.traded) (⟨true,false,.incomeDistribution 1000000 true false⟩)

def «US:1446#28.0» : Site where
  address := ⟨"US:1446", 28, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/g/1"
  words := "regulations providing for the application of this section in the case of publicly traded partnerships, and"
  message := "Check publicly traded partnership and regulatory reductions"
  sample := "credits-us-1446"
  replay := 13567
  basis := "另用公开交易合伙企业的应税分配例子，按合伙人身份选税率，排除视为公司的企业。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://www.irs.gov/publications/p515"]
  lemma := "TaxLaw.PartnershipEvidence.ptp_exceptions"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.traded) (⟨true,false,.incomeDistribution 1000000 true false⟩)

def «US:1446#29.0» : Site where
  address := ⟨"US:1446", 29, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/g/2"
  words := "regulations providing—"
  message := "Section 6655 corporate installment timing with regulatory adjustments"
  sample := "credits-us-1446"
  replay := 13567
  basis := "全年常规法及固定预测。检验 500 美元门槛、上年安全港条件、四期日期和节假日。返回每期税额的精确美分分数。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6655&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i8804w--2025.pdf", "https://www.irs.gov/pub/irs-prior/f8804w--2025.pdf"]
  lemma := "TaxLaw.PartnershipEvidence.installment_limits"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.installments) (TaxLaw.PartnershipEvidence.forecast)

def «US:1446#30.0» : Site where
  address := ⟨"US:1446", 30, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/g/2/A"
  words := "that, for purposes of section 6655, the withholding tax imposed under this section shall be treated as a tax imposed by section 11 and any partnership required to pay such tax shall be treated as a corporation, and"
  message := "Section 6655 corporate installment timing with regulatory adjustments"
  sample := "credits-us-1446"
  replay := 13567
  basis := "全年常规法及固定预测。检验 500 美元门槛、上年安全港条件、四期日期和节假日。返回每期税额的精确美分分数。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6655&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i8804w--2025.pdf", "https://www.irs.gov/pub/irs-prior/f8804w--2025.pdf"]
  lemma := "TaxLaw.PartnershipEvidence.installment_limits"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.installments) (TaxLaw.PartnershipEvidence.forecast)

def «US:1446#31.0» : Site where
  address := ⟨"US:1446", 31, 0⟩
  digest := "dfb6863bcecbcdd62eab7db01771ff0ab251786878b7fc46359da430faf559a8"
  locator := "US:1446/g/2/B"
  words := "appropriate adjustments in applying section 6655 with respect to such withholding tax."
  message := "Section 6655 corporate installment timing with regulatory adjustments"
  sample := "credits-us-1446"
  replay := 13567
  basis := "全年常规法及固定预测。检验 500 美元门槛、上年安全港条件、四期日期和节假日。返回每期税额的精确美分分数。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1446&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6655&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i8804w--2025.pdf", "https://www.irs.gov/pub/irs-prior/f8804w--2025.pdf"]
  lemma := "TaxLaw.PartnershipEvidence.installment_limits"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.PartnershipEvidence.installments) (TaxLaw.PartnershipEvidence.forecast)

def «US:148#118.0» : Site where
  address := ⟨"US:148", 118, 0⟩
  digest := "4edf48ea0cf1659aef14c6ae5f82316c9e66c4ed071619d3ac64687e25dc05ca"
  locator := "US:148/f/4/C/xii"
  words := "For purposes of this subparagraph, payments of principal on the bonds which are part of the construction issue shall not be treated as an expenditure of the available construction proceeds of the issue."
  message := "Exclude debt principal payments"
  sample := "credits-us-148"
  replay := 13589
  basis := "把本期发行债券的本金从五个累计支出额中扣除，重算各期达标和合理尾款。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section148&num=0&edition=prelim"]
  lemma := "TaxLaw.OrganizationEvidence.additional_principal"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.construction) (TaxLaw.OrganizationEvidence.constructionYear)

def «US:2031#5.2» : Site where
  address := ⟨"US:2031", 5, 2⟩
  digest := "299d1a66e38c815a3ca9a5bf7927c4380b1412bc81775aef2fd04ad9039c696a"
  locator := "US:2031/c/2"
  words := "For purposes of paragraph (1), the term “applicable percentage” means 40 percent reduced (but not below zero) by 2 percentage points for each percentage point (or fraction thereof) by which the value of the qualified conservation easement is less than 30 percent of the value of the land (determined without regard to the value of such easement and reduced by the value of any retained development right (as defined in paragraph (5))). The values taken into account under the preceding sentence shall be such values as of the date of the contribution referred to in paragraph (8)(B)."
  message := "Resolve unrounded statutory fraction and Schedule U three-decimal presentation."
  sample := "income-us-2031"
  replay := 10980
  basis := "按精确比例计算短差并向上取整，单列 Schedule U 的三位小数四舍五入。证明截断至三位后计算短差与条文的百分比相等。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section2031&num=0&edition=prelim", "https://www.irs.gov/pub/irs-access/f706su_accessible.pdf"]
  lemma := "TaxLaw.ValuationEvidence.keep_statutory_fraction"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ValuationEvidence.percentages) (TaxLaw.ValuationEvidence.timber)

def «US:3131#59.0» : Site where
  address := ⟨"US:3131", 59, 0⟩
  digest := "1b30a2af15b5f839b836992f3de1cb947140b1d4223d235a0b2b0322da129b67"
  locator := "US:3131/g/1"
  words := "regulations or other guidance to prevent the avoidance of the purposes of the limitations under this section,"
  message := "Apply anti-abuse rules"
  sample := "credits-us-3131"
  replay := 12087
  basis := "核对联合雇佣、休假资格偏向、跨代发机构重复及已收税款。原例按剩余日数、金额和当季工资重算，多领可追缴。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3131&num=0&edition=prelim", "https://www.irs.gov/newsroom/tax-credits-for-paid-leave-under-the-american-rescue-plan-act-of-2021-what-is-an-eligible-employer", "https://www.irs.gov/irb/2023-32_IRB"]
  lemma := "TaxLaw.ReviewProcedure.leave_caps_joint_workers_and_tenure"
  rule := TaxLaw.ReviewProcedure.policyRule false

def «US:3132#50.0» : Site where
  address := ⟨"US:3132", 50, 0⟩
  digest := "551cee94dd77393d8e33b73072760e6d9148931b17a969bb6a4dc9bd34a45db1"
  locator := "US:3132/g/1"
  words := "regulations or other guidance to prevent the avoidance of the purposes of the limitations under this section,"
  message := "Apply anti-abuse rules"
  sample := "credits-us-3132"
  replay := 12088
  basis := "核对联合雇佣、休假资格偏向、跨代发机构重复及已收税款。原例按剩余日数、金额和当季工资重算，多领可追缴。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3132&num=0&edition=prelim", "https://www.irs.gov/newsroom/tax-credits-for-paid-leave-under-the-american-rescue-plan-act-of-2021-what-is-an-eligible-employer", "https://www.irs.gov/irb/2023-32_IRB"]
  lemma := "TaxLaw.ReviewProcedure.leave_caps_joint_workers_and_tenure"
  rule := TaxLaw.ReviewProcedure.policyRule true

def «US:3134#36.0» : Site where
  address := ⟨"US:3134", 36, 0⟩
  digest := "e8674f23cc3e10d37582b15faf911a93c556901c1f97e266bb031e50ae9217ed"
  locator := "US:3134/c/4/B/ii"
  words := "For purposes of this section, amounts treated as wages under clause (i) shall be treated as paid with respect to any employee (and with respect to any period) to the extent that such amounts are properly allocable to such employee (and to such period) in such manner as the Secretary may prescribe. Except as otherwise provided by the Secretary, such allocation shall be treated as properly made if made on the basis of being pro rata among periods of coverage."
  message := "Allocate health cost pro rata"
  sample := "credits-us-3134"
  replay := 12090
  basis := "在同一保障档剔除税后金额，按雇员保障天数和合资格时段分摊，合并工资再应用一万美元上限。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3134&num=0&edition=prelim", "https://www.irs.gov/irb/2021-11_IRB", "https://www.irs.gov/irb/2021-34_IRB"]
  lemma := "TaxLaw.ReviewProcedure.only_suspension_days_at_eighty"
  rule := TaxLaw.ReviewProcedure.proRataRule

def «US:3134#58.0» : Site where
  address := ⟨"US:3134", 58, 0⟩
  digest := "e8674f23cc3e10d37582b15faf911a93c556901c1f97e266bb031e50ae9217ed"
  locator := "US:3134/h/2"
  words := "Terms used in the preceding sentence which are also used in section 7A(g) or 7(a)(37)(J) of the Small Business Act shall, when applied in connection with either such section, have the same meaning as when used in such section, respectively."
  message := "Determine nonforgiveness under the governing PPP program"
  sample := "credits-us-3134"
  replay := 12090
  basis := "按 SBA 表 3508S 的首尾均计日口径核验 8 至 24 周。依据正式决定和实报支出，以整美元算支撑豁免的最低工资额。原例有 400 美元可回到 ERC 工资。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3134&num=0&edition=prelim", "https://www.irs.gov/irb/2021-11_IRB", "https://www.irs.gov/irb/2021-34_IRB", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title15-section636m&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title15-section636&num=0&edition=prelim", "https://home.treasury.gov/system/files/136/PPP--Forgiveness-Application-and-Instructions--3508S-7-30-2021-508.pdf"]
  lemma := "TaxLaw.ReviewProcedure.only_reported_costs_support_forgiveness"
  rule := TaxLaw.ReviewProcedure.forgivenessRule

def «US:3134#73.0» : Site where
  address := ⟨"US:3134", 73, 0⟩
  digest := "e8674f23cc3e10d37582b15faf911a93c556901c1f97e266bb031e50ae9217ed"
  locator := "US:3134/m"
  words := "The Secretary shall issue such forms, instructions, regulations, and other guidance as are necessary—"
  message := "Apply Treasury reporting guidance"
  sample := "credits-us-3134"
  replay := 12090
  basis := "把集团内同一雇员的工资和租回记录合计一次，按实际雇主分配。核对代发责任、941 系列表格和晚申领禁令。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3134&num=0&edition=prelim", "https://www.irs.gov/irb/2021-11_IRB", "https://www.irs.gov/irb/2021-34_IRB", "https://www.irs.gov/newsroom/irs-frequently-asked-questions-faqs-address-employee-retention-credits-under-erc-compliance-provisions-of-the-one-big-beautiful-bill"]
  lemma := "TaxLaw.ReviewProcedure.leaseback_cannot_reset_cap"
  rule := TaxLaw.ReviewProcedure.reportingRule

def «US:3134#76.0» : Site where
  address := ⟨"US:3134", 76, 0⟩
  digest := "e8674f23cc3e10d37582b15faf911a93c556901c1f97e266bb031e50ae9217ed"
  locator := "US:3134/m/3"
  words := "to prevent the avoidance of the purposes of the limitations under this section, including through the leaseback of employees."
  message := "Related employers and anti-abuse"
  sample := "credits-us-3134"
  replay := 12090
  basis := "把集团内同一雇员的工资和租回记录合计一次，按实际雇主分配。核对代发责任、941 系列表格和晚申领禁令。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section3134&num=0&edition=prelim", "https://www.irs.gov/irb/2021-11_IRB", "https://www.irs.gov/irb/2021-34_IRB", "https://www.irs.gov/newsroom/irs-frequently-asked-questions-faqs-address-employee-retention-credits-under-erc-compliance-provisions-of-the-one-big-beautiful-bill"]
  lemma := "TaxLaw.ReviewProcedure.leaseback_cannot_reset_cap"
  rule := TaxLaw.ReviewProcedure.reportingRule

def «US:35#102.0» : Site where
  address := ⟨"US:35", 102, 0⟩
  digest := "3491d14f4d34830aaa4f8ae6f4c21e3c95492770fd97a15d0992b10154a6f68b"
  locator := "US:35/g/12/B/ii"
  words := "section 36B(f)(2) shall not apply with respect to such taxpayer for such taxable year, except that if such taxpayer received any advance payments under section 7527 for any month in such taxable year and is later allowed a credit under section 36B for such taxable year, then the amount determined under clause (i) shall be substituted for the amount determined under section 36B(f)(2)."
  message := "Apply the §36B(f)(2) substitution and cap through the original Form 8885 and 8962 worksheets."
  sample := "credits-us-35"
  replay := 11613
  basis := "2021 年的一份 8885 与 8962，采用普通 Table 5 限额。证明两张表互相抵减后的正净增税等于合并超额受限的结果。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section35&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section36B&num=0&edition=prelim", "https://www.irs.gov/pub/irs-prior/i8885--2021.pdf", "https://www.irs.gov/pub/irs-prior/i8962--2021.pdf"]
  lemma := "TaxLaw.HistoricalCreditEvidence.substitution"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HistoricalCreditEvidence.health) (TaxLaw.HistoricalCreditEvidence.jointCredit)

def «US:401#448.1» : Site where
  address := ⟨"US:401", 448, 1⟩
  digest := "271d240d000d1e8fe35520e9602f24e83ade30d8e1c06c676a34dcd9d8f9ebcc"
  locator := "US:401/k/8/B"
  words := "For purposes of subparagraph (A), the term “excess contributions” means, with respect to any plan year, the excess of—"
  message := "Supply regulator-approved maximum after percentage leveling, including catch-up exclusions."
  sample := "corporate-us-401"
  replay := 16025
  basis := "自已汇总并扣除法定排除额的参与人清单计算。先按最高比例压低超额，再按最高金额分配，尾差美分按清单顺序保留。另减每名员工尚可计为追补的限额。结果为本金，收益另核。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s401/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol6/xhtml/CFR-2025-title26-vol6-sec1-401k-2.html", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol7/xhtml/CFR-2025-title26-vol7-sec1-414v-1.html"]
  lemma := "TaxLaw.ReviewCorporate.percentage_then_dollars"
  rule := TaxLaw.ReviewCorporate.testSupplement false

def «US:401#663.1» : Site where
  address := ⟨"US:401", 663, 1⟩
  digest := "271d240d000d1e8fe35520e9602f24e83ade30d8e1c06c676a34dcd9d8f9ebcc"
  locator := "US:401/m/6/B"
  words := "For purposes of subparagraph (A), the term “excess aggregate contributions” means, with respect to any plan year, the excess of—"
  message := "Determine maximum using highest percentage first."
  sample := "corporate-us-401"
  replay := 16025
  basis := "自已汇总并扣除法定排除额的参与人清单计算。先按最高比例压低超额，再按最高金额分配，尾差美分按清单顺序保留。采用 26 CFR §1.401(m)-2(b)(2) 的金额顺序与例 1 前六步，例 (vii) 把 B、C 的姓名对调。结果为本金，收益另核。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s401/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol6/xhtml/CFR-2025-title26-vol6-sec1-401m-2.html", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol7/xhtml/CFR-2025-title26-vol7-sec1-414v-1.html"]
  lemma := "TaxLaw.ReviewCorporate.percentage_then_dollars"
  rule := TaxLaw.ReviewCorporate.testSupplement true

def «US:4052#31.0» : Site where
  address := ⟨"US:4052", 31, 0⟩
  digest := "956aef5fb0a54f6c0ca84e34558dc6e8613c941b69f7e5eee4616f6368fabaa3"
  locator := "US:4052/d"
  words := "Under regulations prescribed by the Secretary, rules similar to the rules of subsections (c) and (d) of section 4216 (relating to partial payments) shall apply for purposes of this subchapter."
  message := "Apply 4216 partial-payment rules to installments"
  sample := "credits-us-4052"
  replay := 12143
  basis := "将实际分期价款与首销价格对账。§145.4052-1(a)(5) 和 Publication 510 明定应税首次零售或租赁时即产生全部税负。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4052&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4216&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-145.4052-1", "https://www.irs.gov/publications/p510"]
  lemma := "TaxLaw.ReviewProcedure.price_schedule_independent"
  rule := TaxLaw.ReviewProcedure.installmentRule

def «US:4064#15.0» : Site where
  address := ⟨"US:4064", 15, 0⟩
  digest := "84c16378b9590744aa442e6348adcfac995f126156836385295426335bc975bf"
  locator := "US:4064/b/6"
  words := "The term “EPA Administrator” means the Administrator of the Environmental Protection Agency."
  message := "Verify EPA classification"
  sample := "credits-us-4064"
  replay := 12145
  basis := "核对 EPA 车型与年份、覆盖元月一日的生产年度、测试规则及其非技术修订的 12 个月提前期。按 EPA 确认的高油耗税里程重算。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4064&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-48.4064-1", "https://www.epa.gov/fueleconomy/gas-guzzler-tax", "https://www.irs.gov/pub/irs-pdf/f6197.pdf"]
  lemma := "TaxLaw.ReviewProcedure.mileage_type_and_lead_time"
  rule := TaxLaw.ReviewProcedure.economyRule

def «US:4064#20.0» : Site where
  address := ⟨"US:4064", 20, 0⟩
  digest := "84c16378b9590744aa442e6348adcfac995f126156836385295426335bc975bf"
  locator := "US:4064/c/3"
  words := "Testing and calculation procedures applicable to a model year, and any amendment to such procedures (other than a technical or clerical amendment), shall be promulgated not less than 12 months before the model year to which such procedures apply."
  message := "Applicable model-year testing and adjustment rules"
  sample := "credits-us-4064"
  replay := 12145
  basis := "核对 EPA 车型与年份、覆盖元月一日的生产年度、测试规则及其非技术修订的 12 个月提前期。按 EPA 确认的高油耗税里程重算。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4064&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-48.4064-1", "https://www.epa.gov/fueleconomy/gas-guzzler-tax", "https://www.irs.gov/pub/irs-pdf/f6197.pdf"]
  lemma := "TaxLaw.ReviewProcedure.mileage_type_and_lead_time"
  rule := TaxLaw.ReviewProcedure.economyRule

def «US:4082#28.0» : Site where
  address := ⟨"US:4082", 28, 0⟩
  digest := "df9a29f8a9c654d4b8aa6d31610bb298be2a70b4a16c57978032fe12fb3553ca"
  locator := "US:4082/g"
  words := "The Secretary shall prescribe such regulations as may be necessary to carry out this section, including regulations requiring the conspicuous labeling of retail diesel fuel and kerosene pumps and other delivery facilities to assure that persons are aware of which fuel is available only for nontaxable uses."
  message := "Regulatory certifications"
  sample := "credits-us-4082"
  replay := 12340
  basis := "依规定判断零售通知义务及知识推定，对照实际用途与除外用途计算该项销售或使用罚额。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4082/", "https://uscode.house.gov/us/usc/119-142/t26/s6715/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-sec48-4082-2.pdf"]
  lemma := "TaxLaw.ReviewCorporate.fuel_uses_and_exception"
  rule := TaxLaw.ReviewCorporate.deliveryNotice true

def «US:4082#29.0» : Site where
  address := ⟨"US:4082", 29, 0⟩
  digest := "df9a29f8a9c654d4b8aa6d31610bb298be2a70b4a16c57978032fe12fb3553ca"
  locator := "US:4082/h"
  words := "For tax on train and certain bus uses of fuel purchased tax-free, see subsections (a)(1) and (d)(3) of section 4041."
  message := "Check 4041 liability"
  sample := "credits-us-4082"
  replay := 12340
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4082/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s4041/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:4041/a/1", "US:4041/d/3"]

def «US:4216#43.0» : Site where
  address := ⟨"US:4216", 43, 0⟩
  digest := "18578cbf3c1a00f5a6ffed8be581ad9a9337a19c4af4ddb493f766602b686e1d"
  locator := "US:4216/e/4"
  words := "For purposes of this section and section 6416(b)(1), the term “local advertising” means only advertising which—"
  message := "Purchaser arranged permitted media naming article and retail location"
  sample := "credits-us-4216"
  replay := 12323
  basis := "按广告发起方、商品和零售地点、媒介重新计算是否为当地广告，叠加逐笔与季度 5% 及次年退款限制。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4216/", "https://uscode.house.gov/us/usc/119-142/t26/s6416/"]
  lemma := "TaxLaw.ReviewCorporate.price_refund_and_locality"
  rule := TaxLaw.ReviewCorporate.advertising

def «US:4216#44.0» : Site where
  address := ⟨"US:4216", 44, 0⟩
  digest := "18578cbf3c1a00f5a6ffed8be581ad9a9337a19c4af4ddb493f766602b686e1d"
  locator := "US:4216/e/4/A"
  words := "is initiated or obtained by the purchaser or any subsequent vendee,"
  message := "Purchaser arranged permitted media naming article and retail location"
  sample := "credits-us-4216"
  replay := 12323
  basis := "按广告发起方、商品和零售地点、媒介重新计算是否为当地广告，叠加逐笔与季度 5% 及次年退款限制。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4216/", "https://uscode.house.gov/us/usc/119-142/t26/s6416/"]
  lemma := "TaxLaw.ReviewCorporate.price_refund_and_locality"
  rule := TaxLaw.ReviewCorporate.advertising

def «US:4216#45.0» : Site where
  address := ⟨"US:4216", 45, 0⟩
  digest := "18578cbf3c1a00f5a6ffed8be581ad9a9337a19c4af4ddb493f766602b686e1d"
  locator := "US:4216/e/4/B"
  words := "names the article for which the price is determinable under this section and states the location at which such article may be purchased at retail, and"
  message := "Purchaser arranged permitted media naming article and retail location"
  sample := "credits-us-4216"
  replay := 12323
  basis := "按广告发起方、商品和零售地点、媒介重新计算是否为当地广告，叠加逐笔与季度 5% 及次年退款限制。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4216/", "https://uscode.house.gov/us/usc/119-142/t26/s6416/"]
  lemma := "TaxLaw.ReviewCorporate.price_refund_and_locality"
  rule := TaxLaw.ReviewCorporate.advertising

def «US:4216#46.0» : Site where
  address := ⟨"US:4216", 46, 0⟩
  digest := "18578cbf3c1a00f5a6ffed8be581ad9a9337a19c4af4ddb493f766602b686e1d"
  locator := "US:4216/e/4/C"
  words := "is broadcast over a radio station or television station, appears in a newspaper or magazine, or is displayed by means of an outdoor advertising sign or poster."
  message := "Purchaser arranged permitted media naming article and retail location"
  sample := "credits-us-4216"
  replay := 12323
  basis := "按广告发起方、商品和零售地点、媒介重新计算是否为当地广告，叠加逐笔与季度 5% 及次年退款限制。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4216/", "https://uscode.house.gov/us/usc/119-142/t26/s6416/"]
  lemma := "TaxLaw.ReviewCorporate.no_exclusion_for_unlisted_media"
  rule := TaxLaw.ReviewCorporate.advertising

def «US:4222#3.0» : Site where
  address := ⟨"US:4222", 3, 0⟩
  digest := "ff08e79703a6902d5bbd14f92c960f2decdc2e297f3bc0cceef393a95ff2823a"
  locator := "US:4222/b/3"
  words := "Subsection (a) shall apply to purchases and sales by the United States only to the extent provided by regulations prescribed by the Secretary."
  message := "Federal transactions subject to regulations"
  sample := "credits-us-4222"
  replay := 12321
  basis := "依据 26 CFR §§48.4222(b)-1(c)、48.4222(d)-1 核对美国政府订单文件和特殊交易双方登记，判定范围限于登记。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4222/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-sec48-4222c-1.pdf"]
  lemma := "TaxLaw.ReviewCorporate.red_cross_and_federal_notation"
  rule := TaxLaw.ReviewCorporate.federalRegistration

def «US:4222#10.0» : Site where
  address := ⟨"US:4222", 10, 0⟩
  digest := "ff08e79703a6902d5bbd14f92c960f2decdc2e297f3bc0cceef393a95ff2823a"
  locator := "US:4222/d"
  words := "The provisions of this section may be extended to, and made applicable with respect to, the exemptions provided by sections 4053(6), 4064(b)(1)(C), 4101, and 4182(b), and the exemptions authorized under section 4293 in respect of the taxes imposed by this chapter, to the extent provided by regulations prescribed by the Secretary."
  message := "Other statutory extensions by regulation"
  sample := "credits-us-4222"
  replay := 12321
  basis := "依据 26 CFR §§48.4222(b)-1(c)、48.4222(d)-1 核对美国政府订单文件和特殊交易双方登记，判定范围限于登记。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4222/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-sec48-4222c-1.pdf"]
  lemma := "TaxLaw.ReviewCorporate.red_cross_and_federal_notation"
  rule := TaxLaw.ReviewCorporate.federalRegistration

def «US:4261#29.0» : Site where
  address := ⟨"US:4261", 29, 0⟩
  digest := "49b1869aabd28c1ced4183d5908311279236d326a1f95b737b9595046702c794"
  locator := "US:4261/e/4/C"
  words := "For purposes of subparagraph (A), in the case of the tax imposed by subsection (b), the beginning of the domestic segment shall be treated as the taxable event."
  message := "Calendar-year indexed amounts"
  sample := "credits-us-4261"
  replay := 12156
  basis := "逐航段核算 2024 至 2027 年公布费额。通常以始飞年计，跨年度预购时用较早付款年度，并剔除乡村机场航段。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4261&num=0&edition=prelim", "https://www.irs.gov/irb/2023-48_IRB", "https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=19", "https://www.irs.gov/pub/irs-drop/rp-25-32.pdf#page=26", "https://www.irs.gov/pub/irs-drop/rp-26-35.pdf#page=22"]
  lemma := "TaxLaw.ReviewProcedure.departure_year_and_prepaid_fare"
  rule := TaxLaw.ReviewProcedure.segmentRule

def «US:4262#19.0» : Site where
  address := ⟨"US:4262", 19, 0⟩
  digest := "6c71505b694b4243c4960ece512fc6ae2b116c89852b1d411496b996d4a52918"
  locator := "US:4262/d"
  words := "For purposes of this part, the term “transportation” includes layover or waiting time and movement of the aircraft in deadhead service."
  message := "Include waiting and deadhead"
  sample := "credits-us-4262"
  replay := 12157
  basis := "等候与调机的另付金额按旅客和货物分配至相应旅程，扣除境外部分并继承已有路线和飞机豁免。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4262&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4261&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.separately_allocable_charges"
  rule := TaxLaw.ReviewProcedure.charterRule false

def «US:4263#4.0» : Site where
  address := ⟨"US:4263", 4, 0⟩
  digest := "63d6beb3c9cc0a745736ac8a2c092c966f2e6ef494942a5ff78b522542ec0b9d"
  locator := "US:4263/e"
  words := "In applying this subchapter to a round trip, such round trip shall be considered to consist of transportation from the point of departure to the destination, and of separate transportation thereafter."
  message := "Treat return as separate transportation"
  sample := "credits-us-4263"
  replay := 12158
  basis := "核验一个可能的分界点。往返、飞出再进入法定西半球北部都产生两段，指定分界点且两种原因重合时只分一次。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4263&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.outside_or_return_leg"
  rule := TaxLaw.ReviewProcedure.splitRule

def «US:4263#5.0» : Site where
  address := ⟨"US:4263", 5, 0⟩
  digest := "63d6beb3c9cc0a745736ac8a2c092c966f2e6ef494942a5ff78b522542ec0b9d"
  locator := "US:4263/f"
  words := "In applying this subchapter to transportation any part of which is outside the northern portion of the Western Hemisphere, if the route of such transportation leaves and reenters the northern portion of the Western Hemisphere, such transportation shall be considered to consist of transportation to a point outside such northern portion, and of separate transportation thereafter. For purposes of this subsection, the term “northern portion of the Western Hemisphere” means the area lying west of the 30th meridian west of Greenwich, east of the international dateline, and north of the Equator, but not including any country of South America."
  message := "Split itinerary leaving and reentering northern Western Hemisphere"
  sample := "credits-us-4263"
  replay := 12158
  basis := "核验一个可能的分界点。往返、飞出再进入法定西半球北部都产生两段，指定分界点且两种原因重合时只分一次。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4263&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.outside_or_return_leg"
  rule := TaxLaw.ReviewProcedure.splitRule

def «US:4272#5.0» : Site where
  address := ⟨"US:4272", 5, 0⟩
  digest := "aa517e432637c9ea0d4e37d3d945dcbf0c14f4723db823fdc0cc9566d2874bd7"
  locator := "US:4272/d"
  words := "For purposes of this part, the term “transportation” includes layover or waiting time and movement of the aircraft in deadhead service."
  message := "Include waiting and deadhead"
  sample := "credits-us-4272"
  replay := 12160
  basis := "等候与调机的另付金额按旅客和货物分配至相应旅程，扣除境外部分并继承已有路线和飞机豁免。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4272&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4271&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.separately_allocable_charges"
  rule := TaxLaw.ReviewProcedure.charterRule true

def «US:4375#6.0» : Site where
  address := ⟨"US:4375", 6, 0⟩
  digest := "265e6900b11a85f6620c5e353f4c752356a8fb2a94a6e30aef5c5a297fed6e79"
  locator := "US:4375/c/3/B"
  words := "An arrangement is described in this subparagraph if under such arrangement fixed payments or premiums are received as consideration for any person’s agreement to provide or arrange for the provision of accident or health coverage to residents of the United States, regardless of how such coverage is provided or arranged to be provided."
  message := "Include qualifying fixed-payment care arrangements"
  sample := "credits-us-4375"
  replay := 12091
  basis := "分别核对保单、收取固定款提供或安排医疗、自保和豁免项目。按实际逐日覆盖人数与截至 2027 财年 IRS 公布的费率核算。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4375&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4377&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-46.4375-1", "https://www.irs.gov/affordable-care-act/patient-centered-outcomes-research-trust-fund-fee-questions-and-answers", "https://www.irs.gov/irb/2026-48_irb#NOT-2026-69"]
  lemma := "TaxLaw.ReviewProcedure.fiscal_boundaries_and_arrangements"
  rule := TaxLaw.ReviewProcedure.pcoriRule true

def «US:4375#9.0» : Site where
  address := ⟨"US:4375", 9, 0⟩
  digest := "265e6900b11a85f6620c5e353f4c752356a8fb2a94a6e30aef5c5a297fed6e79"
  locator := "US:4375/d/2"
  words := "the percentage increase in the projected per capita amount of National Health Expenditures, as most recently published by the Secretary before the beginning of the fiscal year."
  message := "Use published medical expenditure adjustment"
  sample := "credits-us-4375"
  replay := 12091
  basis := "分别核对保单、收取固定款提供或安排医疗、自保和豁免项目。按实际逐日覆盖人数与截至 2027 财年 IRS 公布的费率核算。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4375&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4377&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-46.4375-1", "https://www.irs.gov/affordable-care-act/patient-centered-outcomes-research-trust-fund-fee-questions-and-answers", "https://www.irs.gov/irb/2026-48_irb#NOT-2026-69"]
  lemma := "TaxLaw.ReviewProcedure.fiscal_boundaries_and_arrangements"
  rule := TaxLaw.ReviewProcedure.pcoriRule true

def «US:4376#21.0» : Site where
  address := ⟨"US:4376", 21, 0⟩
  digest := "a629ec3facf4e9817ae65d623fc9eee8a82c41ad05871ba047d43c19235d8042"
  locator := "US:4376/d/2"
  words := "the percentage increase in the projected per capita amount of National Health Expenditures, as most recently published by the Secretary before the beginning of the fiscal year."
  message := "Use published medical expenditure adjustment"
  sample := "credits-us-4376"
  replay := 12092
  basis := "分别核对保单、收取固定款提供或安排医疗、自保和豁免项目。按实际逐日覆盖人数与截至 2027 财年 IRS 公布的费率核算。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4376&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4377&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-46.4376-1", "https://www.irs.gov/affordable-care-act/patient-centered-outcomes-research-trust-fund-fee-questions-and-answers", "https://www.irs.gov/irb/2026-48_irb#NOT-2026-69"]
  lemma := "TaxLaw.ReviewProcedure.fiscal_boundaries_and_arrangements"
  rule := TaxLaw.ReviewProcedure.pcoriRule false

def «US:4462#39.0» : Site where
  address := ⟨"US:4462", 39, 0⟩
  digest := "21245b92f298b672b62da93c583107aaf9c429b5dc24669f71d950180983277d"
  locator := "US:4462/i"
  words := "The Secretary may prescribe such additional regulations as may be necessary to carry out the purposes of this subchapter including, but not limited to, regulations—"
  message := "Customs collection and bond rules"
  sample := "credits-us-4462"
  replay := 12164
  basis := "按进口、国内、保税区和客运核算港费、缴款义务人、最低额及季度期限，核验已经要求提供的海关担保。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4462&num=0&edition=prelim", "https://www.ecfr.gov/current/title-19/section-24.24", "https://www.ecfr.gov/current/title-19/section-113.13", "https://www.ecfr.gov/current/title-19/section-113.62", "https://www.ecfr.gov/current/title-19/section-113.64"]
  lemma := "TaxLaw.ReviewProcedure.quarterly_minimum_and_security"
  rule := TaxLaw.ReviewProcedure.harborRule

def «US:4462#40.0» : Site where
  address := ⟨"US:4462", 40, 0⟩
  digest := "21245b92f298b672b62da93c583107aaf9c429b5dc24669f71d950180983277d"
  locator := "US:4462/i/1"
  words := "providing for the manner and method of payment and collection of the tax imposed by this subchapter,"
  message := "Customs collection and bond rules"
  sample := "credits-us-4462"
  replay := 12164
  basis := "按进口、国内、保税区和客运核算港费、缴款义务人、最低额及季度期限，核验已经要求提供的海关担保。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4462&num=0&edition=prelim", "https://www.ecfr.gov/current/title-19/section-24.24", "https://www.ecfr.gov/current/title-19/section-113.13", "https://www.ecfr.gov/current/title-19/section-113.62", "https://www.ecfr.gov/current/title-19/section-113.64"]
  lemma := "TaxLaw.ReviewProcedure.quarterly_minimum_and_security"
  rule := TaxLaw.ReviewProcedure.harborRule

def «US:4462#41.0» : Site where
  address := ⟨"US:4462", 41, 0⟩
  digest := "21245b92f298b672b62da93c583107aaf9c429b5dc24669f71d950180983277d"
  locator := "US:4462/i/2"
  words := "providing for the posting of bonds to secure payment of such tax,"
  message := "Customs collection and bond rules"
  sample := "credits-us-4462"
  replay := 12164
  basis := "按进口、国内、保税区和客运核算港费、缴款义务人、最低额及季度期限，核验已经要求提供的海关担保。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4462&num=0&edition=prelim", "https://www.ecfr.gov/current/title-19/section-24.24", "https://www.ecfr.gov/current/title-19/section-113.13", "https://www.ecfr.gov/current/title-19/section-113.62", "https://www.ecfr.gov/current/title-19/section-113.64"]
  lemma := "TaxLaw.ReviewProcedure.quarterly_minimum_and_security"
  rule := TaxLaw.ReviewProcedure.harborRule

def «US:4462#43.0» : Site where
  address := ⟨"US:4462", 43, 0⟩
  digest := "21245b92f298b672b62da93c583107aaf9c429b5dc24669f71d950180983277d"
  locator := "US:4462/i/4"
  words := "providing for the remittance or mitigation of penalties and the settlement or compromise of claims."
  message := "Remission, mitigation, compromise"
  sample := "credits-us-4462"
  replay := 12164
  basis := "计算海关处罚或扣押申请期限、临近时效时至少七个工作日的下限、减免裁量和和解提请的条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4462&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title19-section1617&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title19-section1618&num=0&edition=prelim", "https://www.ecfr.gov/current/title-19/section-171.2", "https://www.ecfr.gov/current/title-19/section-171.11"]
  lemma := "TaxLaw.ReviewProcedure.petition_and_grounds"
  rule := TaxLaw.ReviewProcedure.customsRule

def «US:4482#6.0» : Site where
  address := ⟨"US:4482", 6, 0⟩
  digest := "1fc2e135ad4baab0ccb1b11a0cd0f9f650509319005598ca8e85692741a4ea1a"
  locator := "US:4482/b"
  words := "Taxable gross weight shall be determined under regulations prescribed by the Secretary (which regulations may include formulas or other methods for determining the taxable gross weight of vehicles by classes, specifications, or otherwise)."
  message := "Weight classes and adjustments"
  sample := "credits-us-4482"
  replay := 12149
  basis := "按满装备车重、通常拖车、载重、公交车座位和跨州申报重量核算。短期许可证另有期限界线。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4482&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-41.4482(b)-1", "https://www.irs.gov/pub/irs-prior/i2290--2025.pdf"]
  lemma := "TaxLaw.ReviewProcedure.category_and_temporary_permit"
  rule := TaxLaw.ReviewProcedure.weightRule

def «US:4483#3.1» : Site where
  address := ⟨"US:4483", 3, 1⟩
  digest := "f355552f4195a1887173e728e759a254bc7332498323d4bcc5a946827c549fcc"
  locator := "US:4483/d/1/A"
  words := "If—"
  message := "Resolve statutory and instruction thresholds"
  sample := "credits-us-4483"
  replay := 12150
  basis := "按实际及预期农用里程、注册和首份 2290 申报核验。正好 5,000 或 7,500 英里时 §41.4483-3(a) 使用包含上限的判断，保留法条逐字结果。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4483&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-41.4483-3", "https://www.irs.gov/pub/irs-prior/i2290--2025.pdf"]
  lemma := "TaxLaw.ReviewProcedure.regulatory_and_statutory_suspension"
  rule := TaxLaw.ReviewProcedure.mileageRule

def «US:4483#4.1» : Site where
  address := ⟨"US:4483", 4, 1⟩
  digest := "f355552f4195a1887173e728e759a254bc7332498323d4bcc5a946827c549fcc"
  locator := "US:4483/d/1/A/i"
  words := "it is reasonable to expect that the use of any highway motor vehicle on public highways during any taxable period will be less than 5,000 miles, and"
  message := "Resolve statutory and instruction thresholds"
  sample := "credits-us-4483"
  replay := 12150
  basis := "按实际及预期农用里程、注册和首份 2290 申报核验。正好 5,000 或 7,500 英里时 §41.4483-3(a) 使用包含上限的判断，保留法条逐字结果。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4483&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-41.4483-3", "https://www.irs.gov/pub/irs-prior/i2290--2025.pdf"]
  lemma := "TaxLaw.ReviewProcedure.regulatory_and_statutory_suspension"
  rule := TaxLaw.ReviewProcedure.mileageRule

def «US:4483#5.1» : Site where
  address := ⟨"US:4483", 5, 1⟩
  digest := "f355552f4195a1887173e728e759a254bc7332498323d4bcc5a946827c549fcc"
  locator := "US:4483/d/1/A/ii"
  words := "the owner of such vehicle furnishes such information as the Secretary may by forms or regulations require with respect to the expected use of such vehicle,"
  message := "Resolve statutory and instruction thresholds"
  sample := "credits-us-4483"
  replay := 12150
  basis := "按实际及预期农用里程、注册和首份 2290 申报核验。正好 5,000 或 7,500 英里时 §41.4483-3(a) 使用包含上限的判断，保留法条逐字结果。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4483&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-41.4483-3", "https://www.irs.gov/pub/irs-prior/i2290--2025.pdf"]
  lemma := "TaxLaw.ReviewProcedure.regulatory_and_statutory_suspension"
  rule := TaxLaw.ReviewProcedure.mileageRule

def «US:4483#6.1» : Site where
  address := ⟨"US:4483", 6, 1⟩
  digest := "f355552f4195a1887173e728e759a254bc7332498323d4bcc5a946827c549fcc"
  locator := "US:4483/d/1/A"
  words := "then the collection of the tax imposed by section 4481 with respect to the use of such vehicle shall be suspended during the taxable period."
  message := "Resolve statutory and instruction thresholds"
  sample := "credits-us-4483"
  replay := 12150
  basis := "按实际及预期农用里程、注册和首份 2290 申报核验。正好 5,000 或 7,500 英里时 §41.4483-3(a) 使用包含上限的判断，保留法条逐字结果。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4483&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-41.4483-3", "https://www.irs.gov/pub/irs-prior/i2290--2025.pdf"]
  lemma := "TaxLaw.ReviewProcedure.regulatory_and_statutory_suspension"
  rule := TaxLaw.ReviewProcedure.mileageRule

def «US:4484#0.0» : Site where
  address := ⟨"US:4484", 0, 0⟩
  digest := "2a071cd400e0097422abe831487d072ca02349510f380fc7733dafde95850153"
  locator := "US:4484/1"
  words := "For penalties and administrative provisions applicable to this subchapter, see subtitle F."
  message := "Subtitle F administration and penalties"
  sample := "credits-us-4484"
  replay := 12151
  basis := "本句以 see 援引第 F 编的征管和处罚条文。依 §7806(a) 属索引指引。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4484&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC subtitle F, Procedure and Administration"]

def «US:4501#30.0» : Site where
  address := ⟨"US:4501", 30, 0⟩
  digest := "ed5c24a23140123e9aa346d40994dc481b329c673369f0f03366d23cbe117b98"
  locator := "US:4501/f"
  words := "The Secretary shall prescribe such regulations and other guidance as are necessary or appropriate to carry out, and to prevent the avoidance of, the purposes of this section, including regulations and other guidance—"
  message := "Confirm instrument classification and limitations on exceptions"
  sample := "credits-us-4501"
  replay := 12168
  basis := "依 §58.4501-7 重算原例外国发行人。逐笔划定权益、两类优先股、合伙企业本地出资、交易商、计划入账和本雇员净额。集团合计测百万门槛，各关联方单独缴纳。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1504&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-58.4501-1", "https://www.ecfr.gov/current/title-26/section-58.4501-7", "https://www.irs.gov/irb/2025-51_IRB"]
  lemma := "TaxLaw.ReviewProcedure.preferred_and_partner_limits"
  rule := TaxLaw.ReviewProcedure.foreignStockRule

def «US:4501#31.0» : Site where
  address := ⟨"US:4501", 31, 0⟩
  digest := "ed5c24a23140123e9aa346d40994dc481b329c673369f0f03366d23cbe117b98"
  locator := "US:4501/f/1"
  words := "to prevent the abuse of the exceptions provided by subsection (e),"
  message := "Confirm instrument classification and limitations on exceptions"
  sample := "credits-us-4501"
  replay := 12168
  basis := "依 §58.4501-7 重算原例外国发行人。逐笔划定权益、两类优先股、合伙企业本地出资、交易商、计划入账和本雇员净额。集团合计测百万门槛，各关联方单独缴纳。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1504&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-58.4501-1", "https://www.ecfr.gov/current/title-26/section-58.4501-7", "https://www.irs.gov/irb/2025-51_IRB"]
  lemma := "TaxLaw.ReviewProcedure.preferred_and_partner_limits"
  rule := TaxLaw.ReviewProcedure.foreignStockRule

def «US:4501#32.0» : Site where
  address := ⟨"US:4501", 32, 0⟩
  digest := "ed5c24a23140123e9aa346d40994dc481b329c673369f0f03366d23cbe117b98"
  locator := "US:4501/f/2"
  words := "to address special classes of stock and preferred stock, and"
  message := "Confirm instrument classification and limitations on exceptions"
  sample := "credits-us-4501"
  replay := 12168
  basis := "依 §58.4501-7 重算原例外国发行人。逐笔划定权益、两类优先股、合伙企业本地出资、交易商、计划入账和本雇员净额。集团合计测百万门槛，各关联方单独缴纳。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1504&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-58.4501-1", "https://www.ecfr.gov/current/title-26/section-58.4501-7", "https://www.irs.gov/irb/2025-51_IRB"]
  lemma := "TaxLaw.ReviewProcedure.preferred_and_partner_limits"
  rule := TaxLaw.ReviewProcedure.foreignStockRule

def «US:4501#33.0» : Site where
  address := ⟨"US:4501", 33, 0⟩
  digest := "ed5c24a23140123e9aa346d40994dc481b329c673369f0f03366d23cbe117b98"
  locator := "US:4501/f/3"
  words := "for the application of the rules under subsection (d)."
  message := "Apply section 58.4501-7"
  sample := "credits-us-4501"
  replay := 12168
  basis := "依 §58.4501-7 重算原例外国发行人。逐笔划定权益、两类优先股、合伙企业本地出资、交易商、计划入账和本雇员净额。集团合计测百万门槛，各关联方单独缴纳。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1504&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-58.4501-1", "https://www.ecfr.gov/current/title-26/section-58.4501-7", "https://www.irs.gov/irb/2025-51_IRB"]
  lemma := "TaxLaw.ReviewProcedure.preferred_and_partner_limits"
  rule := TaxLaw.ReviewProcedure.foreignStockRule

def «US:4612#1.0» : Site where
  address := ⟨"US:4612", 1, 0⟩
  digest := "0cd309699a065fa559801a26e00cc684d7875a33f231c353c8c9bd97cc6b52cf"
  locator := "US:4612/a/1"
  words := "The term “crude oil” includes crude oil condensates and natural gasoline."
  message := "Crude including condensates and natural gasoline"
  sample := "credits-us-4612"
  replay := 12344
  basis := "按井位、海床权利、产品类别和收货事件判断美国领土及原油范围，联算桶税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4612/", "https://uscode.house.gov/us/usc/119-142/t26/s638/", "https://uscode.house.gov/us/usc/119-142/t26/s4611/"]
  lemma := "TaxLaw.ReviewCorporate.jurisdictions_and_product_classes"
  rule := TaxLaw.ReviewCorporate.oilSupplement

def «US:4612#3.0» : Site where
  address := ⟨"US:4612", 3, 0⟩
  digest := "0cd309699a065fa559801a26e00cc684d7875a33f231c353c8c9bd97cc6b52cf"
  locator := "US:4612/a/3"
  words := "The term “petroleum product” includes crude oil."
  message := "Crude including condensates and natural gasoline"
  sample := "credits-us-4612"
  replay := 12344
  basis := "按井位、海床权利、产品类别和收货事件判断美国领土及原油范围，联算桶税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4612/", "https://uscode.house.gov/us/usc/119-142/t26/s638/", "https://uscode.house.gov/us/usc/119-142/t26/s4611/"]
  lemma := "TaxLaw.ReviewCorporate.jurisdictions_and_product_classes"
  rule := TaxLaw.ReviewCorporate.oilSupplement

def «US:4612#4.0» : Site where
  address := ⟨"US:4612", 4, 0⟩
  digest := "0cd309699a065fa559801a26e00cc684d7875a33f231c353c8c9bd97cc6b52cf"
  locator := "US:4612/a/4/A"
  words := "The term “United States” means the 50 States, the District of Columbia, the Commonwealth of Puerto Rico, any possession of the United States, the Commonwealth of the Northern Mariana Islands, and the Trust Territory of the Pacific Islands."
  message := "Statutory US includes possessions, zones and section 638"
  sample := "credits-us-4612"
  replay := 12344
  basis := "按井位、海床权利、产品类别和收货事件判断美国领土及原油范围，联算桶税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4612/", "https://uscode.house.gov/us/usc/119-142/t26/s638/", "https://uscode.house.gov/us/usc/119-142/t26/s4611/"]
  lemma := "TaxLaw.ReviewCorporate.jurisdictions_and_product_classes"
  rule := TaxLaw.ReviewCorporate.oilSupplement

def «US:4612#5.0» : Site where
  address := ⟨"US:4612", 5, 0⟩
  digest := "0cd309699a065fa559801a26e00cc684d7875a33f231c353c8c9bd97cc6b52cf"
  locator := "US:4612/a/4/B"
  words := "The principles of section 638 shall apply for purposes of the term “United States”."
  message := "Statutory US includes possessions, zones and section 638"
  sample := "credits-us-4612"
  replay := 12344
  basis := "按井位、海床权利、产品类别和收货事件判断美国领土及原油范围，联算桶税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4612/", "https://uscode.house.gov/us/usc/119-142/t26/s638/", "https://uscode.house.gov/us/usc/119-142/t26/s4611/"]
  lemma := "TaxLaw.ReviewCorporate.jurisdictions_and_product_classes"
  rule := TaxLaw.ReviewCorporate.oilSupplement

def «US:4612#6.0» : Site where
  address := ⟨"US:4612", 6, 0⟩
  digest := "0cd309699a065fa559801a26e00cc684d7875a33f231c353c8c9bd97cc6b52cf"
  locator := "US:4612/a/4/C"
  words := "The term “United States” includes any foreign trade zone of the United States."
  message := "Statutory US includes possessions, zones and section 638"
  sample := "credits-us-4612"
  replay := 12344
  basis := "按井位、海床权利、产品类别和收货事件判断美国领土及原油范围，联算桶税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4612/", "https://uscode.house.gov/us/usc/119-142/t26/s638/", "https://uscode.house.gov/us/usc/119-142/t26/s4611/"]
  lemma := "TaxLaw.ReviewCorporate.jurisdictions_and_product_classes"
  rule := TaxLaw.ReviewCorporate.oilSupplement

def «US:4672#10.0» : Site where
  address := ⟨"US:4672", 10, 0⟩
  digest := "feba0564428a88c7bb50562b902e8eea095dcafc356a893216c3390fc934566d"
  locator := "US:4672/b/2"
  words := "The terms “taxable chemical” and “United States” have the respective meanings given such terms by section 4662(a)."
  message := "4662(a) definitions"
  sample := "credits-us-4672"
  replay := 12348
  basis := "按州及属地范围、法定名单、煤来源数量及排除项目核对应税重量与实际税额。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s4672/", "https://uscode.house.gov/us/usc/119-142/t26/s4662/", "https://uscode.house.gov/us/usc/119-142/t26/s4661/", "https://uscode.house.gov/us/usc/119-142/t26/s4612/"]
  lemma := "TaxLaw.ReviewCorporate.geographic_and_weight_limits"
  rule := TaxLaw.ReviewCorporate.chemicalSupplement

def «US:4940#36.0» : Site where
  address := ⟨"US:4940", 36, 0⟩
  digest := "3e735a688424ae51fc1925597103ccbbed57b1c592aac3630eb172323a6c5efc"
  locator := "US:4940/d/3/E"
  words := "The rules of paragraphs (3) and (4) of section 4946(a) shall apply for purposes of subparagraph (B)(ii)."
  message := "Constructive ownership under 4946"
  sample := "credits-us-4940"
  replay := 12103
  basis := "把互不重叠的权益逐层相乘，再按指定亲属和合伙人规则归集。禁止重复亲属转归，核验严格超过的持股门槛。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4940&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4946&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section267&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4946-1"]
  lemma := "TaxLaw.ReviewProcedure.partnership_and_generation_limits"
  rule := TaxLaw.ReviewProcedure.equityRule false

def «US:4943#49.1» : Site where
  address := ⟨"US:4943", 49, 1⟩
  digest := "9a71a5bd28e8942b783dc052e706f374e9e6cd3fa0673e5219fbdf73029cde66"
  locator := "US:4943/d/1"
  words := "In computing the holdings of a private foundation, or a disqualified person (as defined in section 4946) with respect thereto, in any business enterprise, any stock or other interest owned, directly or indirectly, by or for a corporation, partnership, estate, or trust shall be considered as being owned proportionately by or for its shareholders, partners, or beneficiaries. The preceding sentence shall not apply with respect to an income or remainder interest of a private foundation in a trust described in section 4947(a)(2), but only if, in the case of property transferred in trust after May 26, 1969 , such foundation holds only an income interest or only a remainder interest in such trust."
  message := "Proportional ownership after trust exception"
  sample := "credits-us-4943"
  replay := 12115
  basis := "以原例 2,200/10,000 票为例穿透计算。信托分收益及剩余权益，并考虑 1969 年分界和投资决定权。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4943&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4947&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4943-8"]
  lemma := "TaxLaw.ReviewProcedure.split_investment_discretion"
  rule := TaxLaw.ReviewProcedure.businessSliceRule

def «US:4947#6.0» : Site where
  address := ⟨"US:4947", 6, 0⟩
  digest := "37d42e223624e94e04c90c6fac093bba7b95fb4fa46cdfeb5b03ba1595d5208b"
  locator := "US:4947/b/1"
  words := "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section."
  message := "Apply regulations"
  sample := "credits-us-4947"
  replay := 12105
  basis := "扣除时的总值先减遗产税及其他负债，再测 60%。另测永久慈善用途及收入权益届满。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4947&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4947-1", "https://www.ecfr.gov/current/title-26/section-53.4947-2"]
  lemma := "TaxLaw.ReviewProcedure.liability_adjusted_sixty"
  rule := TaxLaw.ReviewProcedure.splitValueRule

def «US:4951#37.0» : Site where
  address := ⟨"US:4951", 37, 0⟩
  digest := "64e20df5352d3ca33ed7317c6f64cb80a8042d34720994d8c631cc500dae6aa4"
  locator := "US:4951/e/4"
  words := "For purposes of subparagraphs (C)(i) and (F), there shall be taken into account indirect stockholdings which would be taken into account under section 267(c), except that, for purposes of this paragraph, section 267(c)(4) shall be treated as providing that the members of the family of an individual are only those individuals described in subparagraph (E) of this paragraph. For purposes of subparagraphs (C) (ii) and (iii), (G), and (H), the ownership of profits or beneficial interests shall be determined in accordance with the rules for constructive ownership of stock provided in section 267(c) (other than paragraph (3) thereof), except that section 267(c)(4) shall be treated as providing that the members of the family of an individual are only those individuals described in subparagraph (E) of this paragraph."
  message := "Indirect holdings under 267(c)"
  sample := "credits-us-4951"
  replay := 12112
  basis := "把互不重叠的权益逐层相乘，再按指定亲属和合伙人规则归集。禁止重复亲属转归，核验严格超过的持股门槛。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4951&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4946&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section267&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4946-1"]
  lemma := "TaxLaw.ReviewProcedure.partnership_and_generation_limits"
  rule := TaxLaw.ReviewProcedure.equityRule true

def «US:4958#23.0» : Site where
  address := ⟨"US:4958", 23, 0⟩
  digest := "2748af362eb1be6fddf9dbebc1559b933b42b9dbae17d3b9d3a7a6d73e7ef028"
  locator := "US:4958/c/4"
  words := "To the extent provided in regulations prescribed by the Secretary, the term “excess benefit transaction” includes any transaction in which the amount of any economic benefit provided to or for the use of a disqualified person is determined in whole or in part by the revenues of 1 or more activities of the organization but only if such transaction results in inurement not permitted under paragraph (3) or (4) of section 501(c), as the case may be. In the case of any such transaction, the excess benefit shall be the amount of the inurement not so permitted."
  message := "Evaluate contingent compensation arrangements"
  sample := "credits-us-4958"
  replay := 12116
  basis := "按收入分成的专条仍保留。核验初次合同固定支付例外和通常的价值差额，原例捐赠人建议基金按全额计。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4958&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4958-4", "https://www.ecfr.gov/current/title-26/section-53.4958-5"]
  lemma := "TaxLaw.ReviewProcedure.revenue_link_preserves_entire_payment"
  rule := TaxLaw.ReviewProcedure.contingentRule

def «US:4965#37.0» : Site where
  address := ⟨"US:4965", 37, 0⟩
  digest := "f1c271468cbd1530b06413dc4ef3c161aa253ef2105c75b4f086178121dcbc8d"
  locator := "US:4965/f"
  words := "The Secretary is authorized to promulgate regulations which provide guidance regarding the determination of the allocation of net income or proceeds of a tax-exempt entity attributable to a transaction to various periods, including before and after the listing of the transaction or the date which is 90 days after the date of the enactment of this section."
  message := "Confirm Treasury allocation and manager status"
  sample := "credits-us-4965"
  replay := 12120
  basis := "按日历年非计划免税实体、逐笔账务归属日、另计赠与、表决权限及知情事实还原原例。后列名短年度可选现金制。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4965&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section11&num=0&edition=prelim", "https://www.irs.gov/irb/2010-33_IRB", "https://www.ecfr.gov/current/title-26/section-53.4965-5", "https://www.ecfr.gov/current/title-26/section-53.4965-6", "https://www.ecfr.gov/current/title-26/section-53.4965-7", "https://www.ecfr.gov/current/title-26/section-53.4965-8"]
  lemma := "TaxLaw.ReviewProcedure.shelter_short_year_and_approval"
  rule := TaxLaw.ReviewProcedure.shelterRule

def «US:4968#29.0» : Site where
  address := ⟨"US:4968", 29, 0⟩
  digest := "1203ac9bda0fed7087367dea775dd3866a2d4370cf6387c60b39a5f512f06c32"
  locator := "US:4968/h"
  words := "The Secretary shall prescribe such regulations or other guidance as may be necessary to prevent avoidance of the tax under this section, including regulations or other guidance to prevent avoidance of such tax through the restructuring of endowment funds or other arrangements designed to reduce or eliminate the value of net investment income or assets subject to the tax imposed by this section."
  message := "Verify affiliate allocation and anti-avoidance determinations"
  sample := "credits-us-4968"
  replay := 12121
  basis := "独立核验关联资产份额的股权、治理权及专款限制。2025 税额与 2026 新分档、财政部反规避义务分年适用。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4968&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-53.4968-3", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-2024-title26-section4968&num=0&edition=2024", "https://www.congress.gov/119/plaws/publ21/PLAW-119publ21.pdf"]
  lemma := "TaxLaw.ReviewProcedure.campus_ownership_and_year"
  rule := TaxLaw.ReviewProcedure.campusRule

def «US:4971#53.0» : Site where
  address := ⟨"US:4971", 53, 0⟩
  digest := "978e43681c8fea71ce72f29efc3ea9e6f73a1d1fdb63ba2606a14e4ae895c196"
  locator := "US:4971/g/6"
  words := "For purposes of this subsection, any term used in this subsection which is also used in section 432 shall have the meaning given such term by section 432."
  message := "Apply section 432 conditions"
  sample := "credits-us-4971"
  replay := 12133
  basis := "从 §432 资金预测和证明年度重算 240 天采用期限、未及时缴款及基准不足。原例是初次危急，缺乏期满或连续三年未达进度的事实。另证较早采用计划后的三年失败。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4971&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section432&num=0&edition=prelim", "https://www.irs.gov/instructions/i5330"]
  lemma := "TaxLaw.ReviewProcedure.deadline_and_prior_progress_failures"
  rule := TaxLaw.ReviewProcedure.fundingRule

def «US:4972#22.0» : Site where
  address := ⟨"US:4972", 22, 0⟩
  digest := "b8ba74da059a1e7984e4c3c21b797a34a2236072e0766d0072d0a4a3a70ee698"
  locator := "US:4972/c/6"
  words := "For purposes of subparagraph (A), the deductible limits under section 404(a)(7) shall first be applied to amounts contributed to a defined benefit plan and then to amounts described in subparagraph (A). Subparagraph (B) shall not apply to contributions made on behalf of the employer or a member of the employer’s family (as defined in section 447(e)(1)). 1 1 See References in Text note below."
  message := "Apply combined limits to defined benefit contributions first"
  sample := "credits-us-4972"
  replay := 12125
  basis := "先算 §404 的个别和合并限额，比较 DB 优先后的配比缴款例外及反向选举。雇主亲属沿用修法前 §447(e)(1)，现行引文已错位。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4972&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section404&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section401&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section447&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/USCODE-2008-title26/pdf/USCODE-2008-title26-subtitleA-chap1-subchapE.pdf#page=8"]
  lemma := "TaxLaw.ReviewProcedure.exclusive_contribution_order"
  rule := TaxLaw.ReviewProcedure.mixedExciseRule

def «US:4975#127.0» : Site where
  address := ⟨"US:4975", 127, 0⟩
  digest := "c536f5fcd02086df8e0da806add205bf7cf8320a6e728733359473e8e3306650"
  locator := "US:4975/e/2"
  words := "The Secretary, after consultation and coordination with the Secretary of Labor or his delegate, may by regulation prescribe a percentage lower than 50 percent for subparagraphs (E) and (G) and lower than 10 percent for subparagraphs (H) and (I)."
  message := "Check regulations for reduced percentage"
  sample := "credits-us-4975"
  replay := 12135
  basis := "2025 年按法定 50%、10% 两档核对。原例提供服务，零持股仍属被限制交易者。另查交易豁免。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4975&num=0&edition=prelim", "https://www.irs.gov/instructions/i5330"]
  lemma := "TaxLaw.ReviewProcedure.service_provider_independent_of_percentage"
  rule := TaxLaw.ReviewProcedure.disqualificationRule

def «US:4975#283.0» : Site where
  address := ⟨"US:4975", 283, 0⟩
  digest := "c536f5fcd02086df8e0da806add205bf7cf8320a6e728733359473e8e3306650"
  locator := "US:4975/h"
  words := "Before sending a notice of deficiency with respect to the tax imposed by subsection (a) or (b), the Secretary shall notify the Secretary of Labor and provide him a reasonable opportunity to obtain a correction of the prohibited transaction or to comment on the imposition of such tax."
  message := "Notify Labor and allow opportunity for correction or comment"
  sample := "credits-us-4975"
  replay := 12135
  basis := "按 §4975(h) 与 ERISA §3003 核验劳工部事先接洽及补正或评论机会、危及征收例外、书面调查和第二层税豁免。仅有天数不能推定机会合理。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4975&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title29-section1203&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.coordination_and_second_tier_waiver"
  rule := TaxLaw.ReviewProcedure.laborRule

def «US:4975#284.0» : Site where
  address := ⟨"US:4975", 284, 0⟩
  digest := "c536f5fcd02086df8e0da806add205bf7cf8320a6e728733359473e8e3306650"
  locator := "US:4975/i"
  words := "For provisions concerning coordination procedures between Secretary of Labor and Secretary of the Treasury with respect to application of tax imposed by this section and for authority to waive imposition of the tax imposed by subsection (b), see section 3003 of the Employee Retirement Income Security Act of 1974."
  message := "ERISA coordination"
  sample := "credits-us-4975"
  replay := 12135
  basis := "按 §4975(h) 与 ERISA §3003 核验劳工部事先接洽及补正或评论机会、危及征收例外、书面调查和第二层税豁免。仅有天数不能推定机会合理。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4975&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title29-section1203&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.coordination_and_second_tier_waiver"
  rule := TaxLaw.ReviewProcedure.laborRule

def «US:4976#12.0» : Site where
  address := ⟨"US:4976", 12, 0⟩
  digest := "30083b1387e123237e4b14f65404df397ceca8f1fcb7e2f9de399eabf83562ec"
  locator := "US:4976/c"
  words := "For purposes of this section, the terms used in this section shall have the same respective meanings as when used in subpart D of part I of subchapter D of chapter 1."
  message := "Apply section 419 and 419A definitions"
  sample := "credits-us-4976"
  replay := 12126
  basis := "先界定福利基金及保险例外。历年关键雇员、退休准备金和分别付款决定应税福利。集体谈判仅排除歧视事由。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4976&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section419&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section419A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section416&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section505&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.bargaining_does_not_remove_key_account"
  rule := TaxLaw.ReviewProcedure.welfareRule

def «US:4979A#18.0» : Site where
  address := ⟨"US:4979A", 18, 0⟩
  digest := "f1c5d36f73133cee1864b6570d481a7a8cf5bc4cdfffd69dead9315d38eea6b4"
  locator := "US:4979A/e"
  words := "For purposes of this section—"
  message := "Apply sections 409 and 4978 definitions"
  sample := "credits-us-4979a"
  replay := 12132
  basis := "承接原例 ESOP 出售及分配。列明合格股票、按全部后代合计测试 5% 例外，另测各类别归属股数或价值超过 25% 的禁令。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4979A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section409&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1042&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4978&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.aggregate_descendants_and_independent_owner_bar"
  rule := TaxLaw.ReviewProcedure.grantRule

def «US:4979A#19.0» : Site where
  address := ⟨"US:4979A", 19, 0⟩
  digest := "f1c5d36f73133cee1864b6570d481a7a8cf5bc4cdfffd69dead9315d38eea6b4"
  locator := "US:4979A/e/1"
  words := "Except as provided in paragraph (2), terms used in this section have the same respective meanings as when used in sections 409 and 4978."
  message := "Apply sections 409 and 4978 definitions"
  sample := "credits-us-4979a"
  replay := 12132
  basis := "承接原例 ESOP 出售及分配。列明合格股票、按全部后代合计测试 5% 例外，另测各类别归属股数或价值超过 25% 的禁令。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4979A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section409&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1042&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4978&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.aggregate_descendants_and_independent_owner_bar"
  rule := TaxLaw.ReviewProcedure.grantRule

def «US:4980#48.0» : Site where
  address := ⟨"US:4980", 48, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/2/C/ii"
  words := "If, by reason of any limitation under section 415, any amount credited to a suspense account under clause (i)(II) may not be allocated to a participant before the close of the 7-year period under such clause—"
  message := "Reallocate 415-limited amounts to others first"
  sample := "credits-us-4980"
  replay := 12134
  basis := "原例当年直接分配。若受 §415 限制，按各账户本年余量计算延期第七年或终止日转给他人和仍待处置的金额。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-24-80.pdf"]
  lemma := "TaxLaw.ReviewProcedure.no_suspense_and_other_accounts_first"
  rule := TaxLaw.ReviewProcedure.releaseRule

def «US:4980#49.0» : Site where
  address := ⟨"US:4980", 49, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/2/C/ii/I"
  words := "such amount shall be allocated to the accounts of other participants, and"
  message := "Reallocate 415-limited amounts to others first"
  sample := "credits-us-4980"
  replay := 12134
  basis := "原例当年直接分配。若受 §415 限制，按各账户本年余量计算延期第七年或终止日转给他人和仍待处置的金额。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-24-80.pdf"]
  lemma := "TaxLaw.ReviewProcedure.no_suspense_and_other_accounts_first"
  rule := TaxLaw.ReviewProcedure.releaseRule

def «US:4980#50.0» : Site where
  address := ⟨"US:4980", 50, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/2/C/ii/II"
  words := "if any portion of such amount may not be allocated to other participants by reason of any such limitation, shall be allocated to the participant as provided in section 415."
  message := "Reallocate 415-limited amounts to others first"
  sample := "credits-us-4980"
  replay := 12134
  basis := "原例当年直接分配。若受 §415 限制，按各账户本年余量计算延期第七年或终止日转给他人和仍待处置的金额。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-24-80.pdf"]
  lemma := "TaxLaw.ReviewProcedure.no_suspense_and_other_accounts_first"
  rule := TaxLaw.ReviewProcedure.releaseRule

def «US:4980#62.0» : Site where
  address := ⟨"US:4980", 62, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/4/A"
  words := "A benefit may not be increased under paragraph (2)(B)(ii) or (3)(A), and an amount may not be allocated to a participant under paragraph (2)(C), if such increase or allocation would result in a failure to meet any requirement under section 401(a)(4) or 415."
  message := "Nondiscrimination and annual additions under 415"
  sample := "credits-us-4980"
  replay := 12134
  basis := "合计本金和收益，复用 2025 年 §415 计算。现职员工按 §414(q) 分组，以同权、同条件、同时生效为前提核对 §§401、410 比例及单列参与期例外。比例测试未过时另查其他合法测试。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section401&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section410&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-2", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-3"]
  lemma := "TaxLaw.ReviewProcedure.income_counts_and_seventy_percent"
  rule := TaxLaw.ReviewProcedure.changeRule

def «US:4980#63.0» : Site where
  address := ⟨"US:4980", 63, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/4/B"
  words := "Any increase in benefits under paragraph (2)(B)(ii) or (3)(A), or any allocation of any amount (or income allocable thereto) to any account under paragraph (2)(C), shall be treated as an annual benefit or annual addition for purposes of section 415."
  message := "Nondiscrimination and annual additions under 415"
  sample := "credits-us-4980"
  replay := 12134
  basis := "合计本金和收益，复用 2025 年 §415 计算。现职员工按 §414(q) 分组，以同权、同条件、同时生效为前提核对 §§401、410 比例及单列参与期例外。比例测试未过时另查其他合法测试。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section401&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section410&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-2", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-3"]
  lemma := "TaxLaw.ReviewProcedure.income_counts_and_seventy_percent"
  rule := TaxLaw.ReviewProcedure.changeRule

def «US:4980#64.0» : Site where
  address := ⟨"US:4980", 64, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/4/C"
  words := "Except as provided by the Secretary, section 415(b)(5)(D) shall not apply to any increase in benefits by reason of this subsection to the extent that the application of this subparagraph does not discriminate in favor of highly compensated employees (as defined in section 414(q))."
  message := "Nondiscrimination and annual additions under 415"
  sample := "credits-us-4980"
  replay := 12134
  basis := "合计本金和收益，复用 2025 年 §415 计算。现职员工按 §414(q) 分组，以同权、同条件、同时生效为前提核对 §§401、410 比例及单列参与期例外。比例测试未过时另查其他合法测试。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section401&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section415&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section410&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-2", "https://www.ecfr.gov/current/title-26/section-1.401(a)(4)-3"]
  lemma := "TaxLaw.ReviewProcedure.income_counts_and_seventy_percent"
  rule := TaxLaw.ReviewProcedure.changeRule

def «US:4980#73.0» : Site where
  address := ⟨"US:4980", 73, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/5/B"
  words := "Present value shall be determined as of the termination date and on the same basis as liabilities of the plan are determined on termination."
  message := "Use termination-date present values"
  sample := "credits-us-4980"
  replay := 12134
  basis := "用计划终止当日负债表中的精算因子折现，核验 60 日修订窗口、即时生效、替代计划移转下限和按比例给付的金额门槛。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.discounted_amendment_requires_same_day"
  rule := TaxLaw.ReviewProcedure.valuationRule

def «US:4980#78.0» : Site where
  address := ⟨"US:4980", 78, 0⟩
  digest := "f044d7977907d5992a92b9c720db730aa6f44e4c7e2232dca9267287626e46ad"
  locator := "US:4980/d/5/E"
  words := "For purposes of paragraph (2)(A), all employers treated as 1 employer under section 414(b), (c), (m), or ( o ) shall be treated as 1 employer."
  message := "Single-employer group"
  sample := "credits-us-4980"
  replay := 12134
  basis := "以关联雇主和服务组织为单位合计继续任职者及替代计划参加者，重算原例 95% 门槛和返还税。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1563&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.corporate_group_crosses_ninety_five"
  rule := TaxLaw.ReviewProcedure.participationRule

def «US:4980B#24.0» : Site where
  address := ⟨"US:4980B", 24, 0⟩
  digest := "d297b1f3eb05a2662b52d1331acde27830662fa081e8a31d329f01ad749ff695"
  locator := "US:4980B/c/4/A/ii"
  words := "For purposes of this subparagraph, if not all persons who are treated as a single employer for purposes of this section have the same taxable year, the taxable years taken into account shall be determined under principles similar to the principles of section 1561."
  message := "Coordinate taxable years under 1561"
  sample := "credits-us-4980b"
  replay := 12097
  basis := "以 §1561 的 12 月 31 日或短税年末为匹配日，取各成员包含该日的税年，合算前期开支、上限和余量。养老金通知项只受固定上限限制。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980B&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1561&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.1561-2"]
  lemma := "TaxLaw.ReviewProcedure.common_date_distinct_years"
  rule := TaxLaw.ReviewProcedure.costRule .continuation

def «US:4980B#138.0» : Site where
  address := ⟨"US:4980B", 138, 0⟩
  digest := "d297b1f3eb05a2662b52d1331acde27830662fa081e8a31d329f01ad749ff695"
  locator := "US:4980B/g/4"
  words := "For purposes of applying subparagraph (B), the qualified beneficiary shall be treated as if he had elected the most favorable coverage in light of the expenses he incurred since the failure first occurred."
  message := "Use most favorable elected coverage"
  sample := "credits-us-4980b"
  replay := 12097
  basis := "按失误后的实际费用比较各可选方案，连同保费和另付的补偿检验是否已恢复至最优财务状况，并列出仍可追溯补正之处。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980B&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.lower_premium_need_not_restore"
  rule := TaxLaw.ReviewProcedure.restorationRule

def «US:4980C#21.0» : Site where
  address := ⟨"US:4980C", 21, 0⟩
  digest := "12e4bd8246ca7a86976928be4a123d8aabb07546581bf0e086175f440bfb4db1"
  locator := "US:4980C/c/1/C"
  words := "For purposes of this paragraph, the terms “model regulation” and “model Act” have the meanings given such terms by section 7702B(g)(2)(B)."
  message := "Use section 7702B(g) model texts"
  sample := "credits-us-4980c"
  replay := 12136
  basis := "§7702B(g) 指定 1993 年 1 月 NAIC 文本及财政部长的判断。对照具体条款、较严州规、直接法定期限，同合同同人同日只计一次，未知时给上下界。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980C&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7702B&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.contract_insured_day_and_state_exception"
  rule := TaxLaw.ReviewProcedure.careRule

def «US:4980D#21.0» : Site where
  address := ⟨"US:4980D", 21, 0⟩
  digest := "e2c6d951c04eb447c3d6d4ad6959b8bad04c75ef5e7137b89036ff2633a4d739"
  locator := "US:4980D/c/3/A/ii"
  words := "For purposes of this subparagraph, if not all persons who are treated as a single employer for purposes of this section have the same taxable year, the taxable years taken into account shall be determined under principles similar to the principles of section 1561."
  message := "Coordinate taxable years under 1561"
  sample := "credits-us-4980d"
  replay := 12098
  basis := "以 §1561 的 12 月 31 日或短税年末为匹配日，取各成员包含该日的税年，合算前期开支、上限和余量。养老金通知项只受固定上限限制。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980D&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1561&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.1561-2"]
  lemma := "TaxLaw.ReviewProcedure.common_date_distinct_years"
  rule := TaxLaw.ReviewProcedure.costRule .chapter100

def «US:4980E#15.0» : Site where
  address := ⟨"US:4980E", 15, 0⟩
  digest := "4111f10f36d949da37c388b41e97c4e9e5a1cc21a1fede5410c89175ff26f818"
  locator := "US:4980E/f"
  words := "Terms used in this section which are also used in section 220 have the respective meanings given such terms in section 220."
  message := "Section 220 eligible classes"
  sample := "credits-us-4980e"
  replay := 12137
  basis := "按 2025 年 HDHP、MSA 资格与雇主人数筛选，Archer 和 HSA 各测同类期间、金额或免赔额比例。HSA 另测议价、家庭人数及一般员工可多领规则。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980E&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section220&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section223&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-54.4980G-3", "https://www.ecfr.gov/current/title-26/section-54.4980G-4", "https://www.ecfr.gov/current/title-26/section-54.4980G-6", "https://www.irs.gov/publications/p969"]
  lemma := "TaxLaw.ReviewProcedure.archer_has_no_high_pay_exception"
  rule := TaxLaw.ReviewProcedure.accountClassRule false

def «US:4980F#8.0» : Site where
  address := ⟨"US:4980F", 8, 0⟩
  digest := "788c1e3b93477be998910e56cdadceea1587ca91ebac39ecbdce6b828920ab7e"
  locator := "US:4980F/c/3/B"
  words := "For purposes of this paragraph, if all persons who are treated as a single employer for purposes of this section do not have the same taxable year, the taxable years taken into account shall be determined under principles similar to the principles of section 1561."
  message := "Align group years under 1561"
  sample := "credits-us-4980f"
  replay := 12099
  basis := "以 §1561 的 12 月 31 日或短税年末为匹配日，取各成员包含该日的税年，合算前期开支、上限和余量。养老金通知项只受固定上限限制。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980F&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1561&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.1561-2"]
  lemma := "TaxLaw.ReviewProcedure.common_date_distinct_years"
  rule := TaxLaw.ReviewProcedure.costRule .benefitReduction

def «US:4980G#2.0» : Site where
  address := ⟨"US:4980G", 2, 0⟩
  digest := "58a9347c44905e733e6bb5af9c6174f218c5f3ecabcf29287f11bf2a0dd91764"
  locator := "US:4980G/c"
  words := "The Secretary shall issue regulations to carry out the purposes of this section, including regulations providing special rules for employers who make contributions to Archer MSAs and health savings accounts during the calendar year."
  message := "Special regulatory groups and methods"
  sample := "credits-us-4980g"
  replay := 12138
  basis := "按 2025 年 HDHP、MSA 资格与雇主人数筛选，Archer 和 HSA 各测同类期间、金额或免赔额比例。HSA 另测议价、家庭人数及一般员工可多领规则。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980G&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section220&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section223&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-54.4980G-3", "https://www.ecfr.gov/current/title-26/section-54.4980G-4", "https://www.ecfr.gov/current/title-26/section-54.4980G-6", "https://www.irs.gov/publications/p969"]
  lemma := "TaxLaw.ReviewProcedure.archer_has_no_high_pay_exception"
  rule := TaxLaw.ReviewProcedure.accountClassRule true

def «US:4980H#33.0» : Site where
  address := ⟨"US:4980H", 33, 0⟩
  digest := "bab2402a91f0f681843cde7024dfa06ec795f755a71e436773b681eea0803690"
  locator := "US:4980H/c/4/B"
  words := "The Secretary, in consultation with the Secretary of Labor, shall prescribe such regulations, rules, and guidance as may be necessary to determine the hours of service of an employee, including rules for the application of this paragraph to employees who are not compensated on an hourly basis."
  message := "30 hours per week or regulatory monthly equivalent and measurement period"
  sample := "credits-us-4980h"
  replay := 12094
  basis := "结合服务时数、非计时日周换算和持续在职者的测量期。原例每月 120 小时计一名等效员工，但低于 130 小时的全职门槛。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4980H&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-54.4980H-1", "https://www.ecfr.gov/current/title-26/section-54.4980H-2", "https://www.ecfr.gov/current/title-26/section-54.4980H-3"]
  lemma := "TaxLaw.ReviewProcedure.equivalent_and_monthly_full_time_differ"
  rule := TaxLaw.ReviewProcedure.hoursRule

def «US:4985#34.0» : Site where
  address := ⟨"US:4985", 34, 0⟩
  digest := "2c9b23f01038687fdc48434327123dcd96aec0f0d6b0d12dcfbe9bdce7196412"
  locator := "US:4985/g"
  words := "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section."
  message := "Antiavoidance regulations"
  sample := "credits-us-4985"
  replay := 12141
  basis := "核对为亲属间接持有的权益、永不失效的限制、实际行权与所得确认、代缴税及 12 个月区间。原授予日晚一天，已超出区间。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4985&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section267&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section83&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.indirect_family_award_and_company_payment"
  rule := TaxLaw.ReviewProcedure.inversionRule

def «US:5000A#8.0» : Site where
  address := ⟨"US:5000A", 8, 0⟩
  digest := "dd84b7f8e1f09e71d06fd8712adbeea39e9425fd030d98ed39e7219077cbded7"
  locator := "US:5000A/c/1/B"
  words := "an amount equal to the national average premium for qualified health plans which have a bronze level of coverage, provide coverage for the applicable family size involved, and are offered through Exchanges for plan years beginning in the calendar year with or within which the taxable year ends."
  message := "National bronze ceiling cannot increase penalty"
  sample := "credits-us-5000a"
  replay := 12096
  basis := "在 2025 年联邦零税率和零定额下，证明任意全国铜级保费上限或缺少该报价均得零。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section5000A&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.5000A-2", "https://www.ecfr.gov/current/title-26/section-1.5000A-3", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title42-section18024&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.zero_for_every_bronze_premium"
  rule := TaxLaw.ReviewProcedure.federalCoverageRule

def «US:5000A#61.0» : Site where
  address := ⟨"US:5000A", 61, 0⟩
  digest := "dd84b7f8e1f09e71d06fd8712adbeea39e9425fd030d98ed39e7219077cbded7"
  locator := "US:5000A/e/4/B"
  words := "The Secretary shall prescribe rules for the collection of the penalty imposed by this section in cases where continuous periods include months in more than 1 taxable year."
  message := "Cross-year carry under 1.5000A-3(j)"
  sample := "credits-us-5000a"
  replay := 12096
  basis := "依联邦规则从前一年结转连续缺保月数，12 月不预计来年。仅首个不足三个月的短间断免除。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section5000A&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.5000A-2", "https://www.ecfr.gov/current/title-26/section-1.5000A-3", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title42-section18024&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.winter_gap_runs_forward_only"
  rule := TaxLaw.ReviewProcedure.federalCoverageRule

def «US:5000A#87.0» : Site where
  address := ⟨"US:5000A", 87, 0⟩
  digest := "dd84b7f8e1f09e71d06fd8712adbeea39e9425fd030d98ed39e7219077cbded7"
  locator := "US:5000A/f/5"
  words := "Any term used in this section which is also used in title I of the Patient Protection and Affordable Care Act shall have the same meaning as when used in such title."
  message := "ACA policy classification"
  sample := "credits-us-5000a"
  replay := 12096
  basis := "核对每月实际参加的团体、个人、旧计划、政府和另行认可计划，区分有限保障与视同已投保，再核验全年缺保。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section5000A&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.5000A-2", "https://www.ecfr.gov/current/title-26/section-1.5000A-3", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title42-section18024&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewProcedure.winter_gap_runs_forward_only"
  rule := TaxLaw.ReviewProcedure.federalCoverageRule

def «US:5000D#5.0» : Site where
  address := ⟨"US:5000D", 5, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/b/1/A"
  words := "the first date on which the manufacturer of such designated drug has in place an agreement described in section 1193(a) of such Act with respect to such drug, or"
  message := "End at earlier agreement or 1192(c)(1) determination"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "以首次签约日或首次同意最高公平价格日，与 HHS 根据 SSA §1192(c)(1) 作决定的日期取早。按“ending on”含末日。原逐日台账提供早先期间、暂停及其他触发事实，重算当日适用费率。已知结束和仍待补证的状态分别处理。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-1/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-2/"]
  lemma := "TaxLaw.ReviewCorporate.agreement_and_determination_stop_separately"
  rule := TaxLaw.ReviewCorporate.negotiationDeadline false

def «US:5000D#6.0» : Site where
  address := ⟨"US:5000D", 6, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/b/1/B"
  words := "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug."
  message := "End at earlier agreement or 1192(c)(1) determination"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "以首次签约日或首次同意最高公平价格日，与 HHS 根据 SSA §1192(c)(1) 作决定的日期取早。按“ending on”含末日。原逐日台账提供早先期间、暂停及其他触发事实，重算当日适用费率。已知结束和仍待补证的状态分别处理。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-1/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-2/"]
  lemma := "TaxLaw.ReviewCorporate.earlier_determination_ends_both"
  rule := TaxLaw.ReviewCorporate.negotiationDeadline false

def «US:5000D#8.0» : Site where
  address := ⟨"US:5000D", 8, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/b/2/A"
  words := "the first date on which the manufacturer of such designated drug and the Secretary of Health and Human Services have agreed to a maximum fair price under an agreement described in section 1193(a) of the Social Security Act, or"
  message := "End at earlier fair price agreement or determination"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "以首次签约日或首次同意最高公平价格日，与 HHS 根据 SSA §1192(c)(1) 作决定的日期取早。按“ending on”含末日。原逐日台账提供早先期间、暂停及其他触发事实，重算当日适用费率。已知结束和仍待补证的状态分别处理。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-1/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-2/"]
  lemma := "TaxLaw.ReviewCorporate.agreement_and_determination_stop_separately"
  rule := TaxLaw.ReviewCorporate.negotiationDeadline true

def «US:5000D#9.0» : Site where
  address := ⟨"US:5000D", 9, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/b/2/B"
  words := "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug."
  message := "End at earlier fair price agreement or determination"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "以首次签约日或首次同意最高公平价格日，与 HHS 根据 SSA §1192(c)(1) 作决定的日期取早。按“ending on”含末日。原逐日台账提供早先期间、暂停及其他触发事实，重算当日适用费率。已知结束和仍待补证的状态分别处理。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-1/", "https://uscode.house.gov/us/usc/119-142/t42/s1320f-2/"]
  lemma := "TaxLaw.ReviewCorporate.earlier_determination_ends_both"
  rule := TaxLaw.ReviewCorporate.negotiationDeadline true

def «US:5000D#35.0» : Site where
  address := ⟨"US:5000D", 35, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/f/1"
  words := "Rules similar to the rules of paragraphs (2) and (4) of section 4132(c) shall apply for purposes of this section."
  message := "4132(c) rules, manufacturer use and importer"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "§5000D(f)(1) 实际仅引入 §4132(c)(2)、(4)。核算输往美国属地的出口例外及 §7652 划拨禁令，并检查对外出口凭据的六个月期限。原提示提到的生产商自用属于另一款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://uscode.house.gov/us/usc/119-142/t26/s4132/", "https://uscode.house.gov/us/usc/119-142/t26/s4221/", "https://uscode.house.gov/us/usc/119-142/t26/s4662/", "https://uscode.house.gov/us/usc/119-142/t26/s7652/"]
  lemma := "TaxLaw.ReviewCorporate.territory_and_export"
  rule := TaxLaw.ReviewCorporate.possessionNegotiation

def «US:5000D#38.0» : Site where
  address := ⟨"US:5000D", 38, 0⟩
  digest := "bcbf0ee4f64ca24651b5ede78d6fca68ca390a247529162aadf8b11a136ec966"
  locator := "US:5000D/h"
  words := "The Secretary shall prescribe such regulations and other guidance as may be necessary to carry out this section."
  message := "Medicare applicable sales allocation and guidance"
  sample := "credits-us-5000d"
  replay := 12319
  basis := "按 2025 年适用的 IRS 指引及其拟议规则，以同价批次的实际适用单位数或 Rev. Proc. 2025-9 的 40% 比例计税。核对统一适用、四季延续、申报后的变更限制与税价是否分列。两个比例分别表示适用单位占比和税额美元数。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5000D/", "https://www.irs.gov/pub/irs-drop/n-23-52.pdf", "https://www.irs.gov/pub/irs-drop/rp-25-09.pdf", "https://www.govinfo.gov/content/pkg/FR-2025-01-02/pdf/2024-31462.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-part47.pdf"]
  lemma := "TaxLaw.ReviewCorporate.lot_share_and_method_lock"
  rule := TaxLaw.ReviewCorporate.medicareSales

def «US:5002#26.0» : Site where
  address := ⟨"US:5002", 26, 0⟩
  digest := "c903e08d7239a573fe342535b6d04ac6b4a7886e39129ed6b61e60f9001dd582"
  locator := "US:5002/b/1"
  words := "For definition of manufacturer of stills, see section 5102."
  message := "5102"
  sample := "credits-us-5002"
  replay := 12352
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5002/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5102/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5102"]

def «US:5002#27.0» : Site where
  address := ⟨"US:5002", 27, 0⟩
  digest := "c903e08d7239a573fe342535b6d04ac6b4a7886e39129ed6b61e60f9001dd582"
  locator := "US:5002/b/2"
  words := "For definition of dealer, see section 5121(c)(3)."
  message := "5121(c)"
  sample := "credits-us-5002"
  replay := 12352
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5002/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5121/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5121/c/3"]

def «US:5002#28.0» : Site where
  address := ⟨"US:5002", 28, 0⟩
  digest := "c903e08d7239a573fe342535b6d04ac6b4a7886e39129ed6b61e60f9001dd582"
  locator := "US:5002/b/3"
  words := "For definitions of wholesale dealers, see section 5121(c)."
  message := "5121(c)"
  sample := "credits-us-5002"
  replay := 12352
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5002/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5121/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5121/c"]

def «US:5002#29.0» : Site where
  address := ⟨"US:5002", 29, 0⟩
  digest := "c903e08d7239a573fe342535b6d04ac6b4a7886e39129ed6b61e60f9001dd582"
  locator := "US:5002/b/4"
  words := "For definitions of retail dealers, see section 5122(c)."
  message := "5122(c)"
  sample := "credits-us-5002"
  replay := 12352
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5002/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5122/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5122/c"]

def «US:5002#30.0» : Site where
  address := ⟨"US:5002", 30, 0⟩
  digest := "c903e08d7239a573fe342535b6d04ac6b4a7886e39129ed6b61e60f9001dd582"
  locator := "US:5002/b/5"
  words := "For definitions of general application to this title, see chapter 79."
  message := "Chapter 79"
  sample := "credits-us-5002"
  replay := 12352
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5002/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter79.html"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC chapter 79"]

def «US:5003#0.0» : Site where
  address := ⟨"US:5003", 0, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/1"
  words := "For provisions authorizing the withdrawal of distilled spirits free of tax for use by Federal or State agencies, see sections 5214(a)(2) and 5313."
  message := "5214(a)(2) and 5313"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s5313/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/2", "US:5313"]

def «US:5003#1.0» : Site where
  address := ⟨"US:5003", 1, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/2"
  words := "For provisions authorizing the withdrawal of distilled spirits free of tax by nonprofit educational organizations, scientific universities or colleges of learning, laboratories, hospitals, blood banks, sanitariums, and charitable clinics, see section 5214(a)(3)."
  message := "5214(a)(3)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/3"]

def «US:5003#2.0» : Site where
  address := ⟨"US:5003", 2, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/3"
  words := "For provisions authorizing the withdrawal of certain imported distilled spirits from customs custody without payment of tax, see section 5232."
  message := "5232"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5232/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5232"]

def «US:5003#3.0» : Site where
  address := ⟨"US:5003", 3, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/4"
  words := "For provisions authorizing the withdrawal of denatured distilled spirits free of tax, see section 5214(a)(1)."
  message := "5214(a)(1)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/1"]

def «US:5003#4.0» : Site where
  address := ⟨"US:5003", 4, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/5"
  words := "For provisions exempting from tax distilled spirits for use in production of vinegar by the vaporizing process, see section 5505(j)."
  message := "5505(j)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5505/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5505/j"]

def «US:5003#5.0» : Site where
  address := ⟨"US:5003", 5, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/6"
  words := "For provisions relating to the withdrawal of wine spirits without payment of tax for use in the production of wine, see section 5373."
  message := "5373"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5373/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5373"]

def «US:5003#6.0» : Site where
  address := ⟨"US:5003", 6, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/7"
  words := "For provisions exempting from tax volatile fruit-flavor concentrates, see section 5511."
  message := "5511"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5511/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5511"]

def «US:5003#7.0» : Site where
  address := ⟨"US:5003", 7, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/8"
  words := "For provisions authorizing the withdrawal of distilled spirits from bonded premises without payment of tax for export, see section 5214(a)(4)."
  message := "5214(a)(4)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/4"]

def «US:5003#8.0» : Site where
  address := ⟨"US:5003", 8, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/9"
  words := "For provisions authorizing withdrawal of distilled spirits without payment of tax to customs bonded warehouses for export, see section 5214(a)(9)."
  message := "5214(a)(9)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/9"]

def «US:5003#9.0» : Site where
  address := ⟨"US:5003", 9, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/10"
  words := "For provisions relating to withdrawal of distilled spirits without payment of tax as supplies for certain vessels and aircraft, see 19 U.S.C. 1309 ."
  message := "19 U.S.C. 1309 "
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t19/s1309/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["19 USC 1309"]

def «US:5003#10.0» : Site where
  address := ⟨"US:5003", 10, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/11"
  words := "For provisions authorizing regulations for withdrawal of distilled spirits for use of United States free of tax, see section 7510."
  message := "7510"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7510/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7510"]

def «US:5003#11.0» : Site where
  address := ⟨"US:5003", 11, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/12"
  words := "For provisions relating to withdrawal of distilled spirits without payment of tax to foreign-trade zones, see 19 U.S.C. 81c ."
  message := "19 U.S.C. 81c "
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t19/s81c/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["19 USC 81c"]

def «US:5003#12.0» : Site where
  address := ⟨"US:5003", 12, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/13"
  words := "For provisions relating to exemption from tax of taxable articles going into the possessions of the United States, see section 7653(b)."
  message := "7653(b)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7653/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7653/b"]

def «US:5003#13.0» : Site where
  address := ⟨"US:5003", 13, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/14"
  words := "For provisions authorizing the withdrawal of distilled spirits without payment of tax for use in certain research, development, or testing, see section 5214(a)(10)."
  message := "5214(a)(10)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/10"]

def «US:5003#14.0» : Site where
  address := ⟨"US:5003", 14, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/15"
  words := "For provisions authorizing the withdrawal of distilled spirits without payment of tax for transfer to manufacturing bonded warehouses for manufacturing for export, see section 5214(a)(6)."
  message := "5214(a)(6)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/6"]

def «US:5003#15.0» : Site where
  address := ⟨"US:5003", 15, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/16"
  words := "For provisions authorizing the withdrawal of articles from the bonded premises of a distilled spirits plant free of tax when contained in an article, see section 5214(a)(11)."
  message := "5214(a)(11)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5214/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5214/a/11"]

def «US:5003#16.0» : Site where
  address := ⟨"US:5003", 16, 0⟩
  digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"
  locator := "US:5003/17"
  words := "For provisions relating to allowance for certain losses in bond, see section 5008(a)."
  message := "5008(a)"
  sample := "credits-us-5003"
  replay := 12358
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5003/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5008/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5008/a"]

def «US:5005#8.0» : Site where
  address := ⟨"US:5005", 8, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/1"
  words := "For provisions requiring bond covering operations at, and withdrawals from, distilled spirits plants, see section 5173."
  message := "5173"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5173/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5173"]

def «US:5005#9.0» : Site where
  address := ⟨"US:5005", 9, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/2"
  words := "For provisions relating to transfer of tax liability to redistiller in case of redistillation, see section 5223."
  message := "5223"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5223/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5223"]

def «US:5005#10.0» : Site where
  address := ⟨"US:5005", 10, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/3"
  words := "For liability for tax on denatured distilled spirits, articles, and volatile fruit-flavor concentrates, see section 5001(a)(5) and (6)."
  message := "5001(a)(5) and (6)"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5001/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5001/a/5", "US:5001/a/6"]

def «US:5005#11.0» : Site where
  address := ⟨"US:5005", 11, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/4"
  words := "For liability for tax on distilled spirits withdrawn free of tax, see section 5001(a)(4)."
  message := "5001(a)(4)"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5001/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5001/a/4"]

def «US:5005#12.0» : Site where
  address := ⟨"US:5005", 12, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/5"
  words := "For liability of wine producer for unlawfully using wine spirits withdrawn for the production of wine, see section 5391."
  message := "5391"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5391/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5391"]

def «US:5005#13.0» : Site where
  address := ⟨"US:5005", 13, 0⟩
  digest := "a537c0d39f773e0a378967df865d4a125a51079a57d6f73643ee9a947497112f"
  locator := "US:5005/f/6"
  words := "For provisions relating to transfer of tax liability for wine, see section 5043(a)(1)(A)."
  message := "5043(a)(1)(A)"
  sample := "credits-us-5005"
  replay := 12360
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5005/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5043/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5043/a/1/A"]

def «US:5006#8.0» : Site where
  address := ⟨"US:5006", 8, 0⟩
  digest := "44329eb5a400404c8a9e0922ebb8ae6792f178c27544aef851f76848b2256e08"
  locator := "US:5006/e"
  words := "For provisions relating to removal of distilled spirits from bonded premises on determination of tax, see section 5213."
  message := "Withdrawal rules"
  sample := "credits-us-5006"
  replay := 12361
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5006/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5213/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5213"]

def «US:5007#2.0» : Site where
  address := ⟨"US:5007", 2, 0⟩
  digest := "26161fc21ff84de1ba01b201eaa567f4971320c581c70e171b276964ab20882c"
  locator := "US:5007/c/1"
  words := "For authority of the Secretary to make determinations and assessments of internal revenue taxes and penalties, see section 6201(a)."
  message := "6201(a)"
  sample := "credits-us-5007"
  replay := 12367
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5007/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6201/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6201/a"]

def «US:5007#3.0» : Site where
  address := ⟨"US:5007", 3, 0⟩
  digest := "26161fc21ff84de1ba01b201eaa567f4971320c581c70e171b276964ab20882c"
  locator := "US:5007/c/2"
  words := "For authority to assess tax on distilled spirits not bonded, see section 5006(c)."
  message := "5006(c)"
  sample := "credits-us-5007"
  replay := 12367
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5007/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5006/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5006/c"]

def «US:5007#4.0» : Site where
  address := ⟨"US:5007", 4, 0⟩
  digest := "26161fc21ff84de1ba01b201eaa567f4971320c581c70e171b276964ab20882c"
  locator := "US:5007/c/3"
  words := "For provisions relating to payment of tax, under certain conditions, on distilled spirits withdrawn free of tax, denatured distilled spirits, articles, and volatile fruit-flavor concentrates, see section 5001(a)(4), (5), and (6)."
  message := "5001(a)(4), (5), and (6)"
  sample := "credits-us-5007"
  replay := 12367
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5007/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5001/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5001/a/4", "US:5001/a/5", "US:5001/a/6"]

def «US:501#85.0» : Site where
  address := ⟨"US:501", 85, 0⟩
  digest := "87c03df8f6cb8a982336760fe6ae87cec5d8ac6665b4f4daeb9b6499f2ed870f"
  locator := "US:501/c/15/B"
  words := "For purposes of subparagraph (A), in determining whether any company or association is described in subparagraph (A), such company or association shall be treated as receiving during the taxable year amounts described in subparagraph (A) which are received during such year by all other companies or associations which are members of the same controlled group as the insurance company or association for which the determination is being made."
  message := "Use aggregate modified control group receipts and premiums"
  sample := "credits-us-501"
  replay := 13576
  basis := "按 §831(b)(2)(C)(ii) 的迁号与 §1563 修正规则汇总控股集团。核验保费占比和员工或家庭重叠。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section831&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1563&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/PLAW-114publ113/pdf/PLAW-114publ113.pdf#page=866"]
  lemma := "TaxLaw.OrganizationEvidence.related_premiums"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.insurer) (TaxLaw.OrganizationEvidence.mutualCompany)

def «US:501#86.0» : Site where
  address := ⟨"US:501", 86, 0⟩
  digest := "87c03df8f6cb8a982336760fe6ae87cec5d8ac6665b4f4daeb9b6499f2ed870f"
  locator := "US:501/c/15/C"
  words := "For purposes of subparagraph (B), the term “controlled group” has the meaning given such term by section 831(b)(2)(B)(ii), 1 except that in applying section 831(b)(2)(B)(ii) 1 for purposes of this subparagraph, subparagraphs (B) and (C) of section 1563(b)(2) shall be disregarded."
  message := "Use aggregate modified control group receipts and premiums"
  sample := "credits-us-501"
  replay := 13576
  basis := "按 §831(b)(2)(C)(ii) 的迁号与 §1563 修正规则汇总控股集团。核验保费占比和员工或家庭重叠。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section501&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section831&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1563&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/PLAW-114publ113/pdf/PLAW-114publ113.pdf#page=866"]
  lemma := "TaxLaw.OrganizationEvidence.related_premiums"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.insurer) (TaxLaw.OrganizationEvidence.mutualCompany)

def «US:5010#8.0» : Site where
  address := ⟨"US:5010", 8, 0⟩
  digest := "c679cff29d232be8aaeb00b092e8f2b272fb1b457ab25f27cdc596a6137b59d3"
  locator := "US:5010/b/2"
  words := "For purposes of this section, the wine content, and the flavors content, of imported distilled spirits shall be established by such chemical analysis, certification, or other methods as may be set forth in regulations prescribed by the Secretary."
  message := "Import proof requirements"
  sample := "credits-us-5010"
  replay := 12353
  basis := "按 27 CFR §§27.41、27.76–77 检查逐次申报证明或获批标准有效税率。有效税率分子按酒液加仑计葡萄酒税，分母按 proof gallon。示例补入每单位 10.79 美元的合成批准记录并重算进口税和分档退款，另验监管机构公布的 $10.27 算例。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5010/", "https://uscode.house.gov/us/usc/119-142/t26/s5001/", "https://uscode.house.gov/us/usc/119-142/t26/s5041/", "https://www.ttb.gov/public-information/industry-circulars/ttb-industry-circular-2022-3", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec27-40.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/xhtml/CFR-2025-title27-vol1-part27-subpartE-subjectgroup-id2686.html"]
  lemma := "TaxLaw.ReviewCorporate.wine_gallons_in_numerator"
  rule := TaxLaw.ReviewCorporate.proofOfImport

def «US:504#6.0» : Site where
  address := ⟨"US:504", 6, 0⟩
  digest := "4d004e782b02a4015565cec944608f415c82187066c61e7384fd2c871eb23e13"
  locator := "US:504/b"
  words := "The Secretary shall prescribe such regulations as may be necessary or appropriate to prevent the avoidance of subsection (a), including regulations relating to a direct or indirect transfer of all or part of the assets of an organization to an organization controlled (directly or indirectly) by the same person or persons who control the transferor organization."
  message := "Check successor and related organization rules"
  sample := "credits-us-504"
  replay := 13570
  basis := "按 §1.504-2 检验转让时段、共同控制、双向累计额、对价及专员认定。规则文字没有明确涵盖的组合保留待核。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section504&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol9/pdf/CFR-2025-title26-vol9-sec1-504-2.pdf"]
  lemma := "TaxLaw.FoundationEvidence.avoidance_and_exception"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.FoundationEvidence.transferee) (TaxLaw.FoundationEvidence.related)

def «US:5041#45.0» : Site where
  address := ⟨"US:5041", 45, 0⟩
  digest := "c929fa30bf799253dd0c2efb189ca10b53202160ea43effc08a32c90b37ad6fc"
  locator := "US:5041/c/8"
  words := "The Secretary may prescribe such regulations as may be necessary to carry out the purposes of this subsection, including regulations to ensure proper calculation of the credit provided in this subsection."
  message := "Producer and transferee records"
  sample := "credits-us-5041"
  replay := 12354
  basis := "按 TTB TR-W7 和现行 §5041(c) 汇总生产商各类葡萄酒用量和受控集团分配，核对移出时受让人义务、生产商所有权及同期书面记录。执行现行阶梯，避免双方同时计入抵免。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5041/", "https://www.ttb.gov/regulated-commodities/beverage-alcohol/cbma/craft-beverage-modernization-and-tax-reform-cbmtra", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec24-278.pdf"]
  lemma := "TaxLaw.ReviewCorporate.wine_credit_follows_producer"
  rule := TaxLaw.ReviewCorporate.wineRecordCredit

def «US:5041#47.0» : Site where
  address := ⟨"US:5041", 47, 0⟩
  digest := "c929fa30bf799253dd0c2efb189ca10b53202160ea43effc08a32c90b37ad6fc"
  locator := "US:5041/e"
  words := "Where the Secretary finds that the revenue will not be endangered thereby, he may by regulation prescribe tolerances (but not greater than ½ of 1 percent) for bottles and other containers, and, if such tolerances are prescribed, no assessment shall be made and no tax shall be collected for any excess in any case where the contents of a bottle or other container are within the limit of the applicable tolerance prescribed."
  message := "Treasury method of measuring quantity"
  sample := "credits-us-5041"
  replay := 12354
  basis := "执行 27 CFR §24.255(c) 同税类连续六期的净容量核对。增减未逾 0.5% 且遵循正常商业惯例时免征超额，否则按移出全量计。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5041/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec24-255.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec24-257.pdf"]
  lemma := "TaxLaw.ReviewCorporate.averaged_over_six_returns"
  rule := TaxLaw.ReviewCorporate.wineQuantityTolerance

def «US:5042#8.0» : Site where
  address := ⟨"US:5042", 8, 0⟩
  digest := "0bfe62ef5118e6e9e26c70159c0473648ca2d0e566e3e447e56d63e4770e1448"
  locator := "US:5042/b/1"
  words := "For provisions relating to exemption of tax on losses of wine (including losses by theft or authorized destruction), see section 5370."
  message := "5370"
  sample := "credits-us-5042"
  replay := 12374
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5042/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5370/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5370"]

def «US:5042#9.0» : Site where
  address := ⟨"US:5042", 9, 0⟩
  digest := "0bfe62ef5118e6e9e26c70159c0473648ca2d0e566e3e447e56d63e4770e1448"
  locator := "US:5042/b/2"
  words := "For provisions exempting from tax samples of wine, see section 5372."
  message := "5372"
  sample := "credits-us-5042"
  replay := 12374
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5042/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5372/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5372"]

def «US:5042#10.0» : Site where
  address := ⟨"US:5042", 10, 0⟩
  digest := "0bfe62ef5118e6e9e26c70159c0473648ca2d0e566e3e447e56d63e4770e1448"
  locator := "US:5042/b/3"
  words := "For provisions authorizing withdrawals of wine free of tax or without payment of tax, see section 5362."
  message := "5362"
  sample := "credits-us-5042"
  replay := 12374
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5042/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5362/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5362"]

def «US:505#14.0» : Site where
  address := ⟨"US:505", 14, 0⟩
  digest := "73834aa84d7d3db0199aa475ed233f9802a09375b5595dfba020035e6989705d"
  locator := "US:505/b/5"
  words := "For purposes of this subsection, the determination as to whether an individual is a highly compensated individual shall be made under rules similar to the rules for determining whether an individual is a highly compensated employee (within the meaning of section 414(q))."
  message := "Apply 414(q) and 414(s) with aggregated employers"
  sample := "credits-us-505"
  replay := 13571
  basis := "2025 日历年在职雇员。汇总雇主后用上年度门槛判定高薪，再单独处理 §414(s) 和 §505(b)(7) 的报酬定义及限额。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section505&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-24-80.pdf"]
  lemma := "TaxLaw.OrganizationEvidence.compensation_years"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.employee) (TaxLaw.OrganizationEvidence.aggregated)

def «US:505#15.0» : Site where
  address := ⟨"US:505", 15, 0⟩
  digest := "73834aa84d7d3db0199aa475ed233f9802a09375b5595dfba020035e6989705d"
  locator := "US:505/b/6"
  words := "For purposes of this subsection, the term “compensation” has the meaning given such term by section 414(s)."
  message := "Apply 414(q) and 414(s) with aggregated employers"
  sample := "credits-us-505"
  replay := 13571
  basis := "2025 日历年在职雇员。汇总雇主后用上年度门槛判定高薪，再单独处理 §414(s) 和 §505(b)(7) 的报酬定义及限额。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section505&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section414&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/n-24-80.pdf"]
  lemma := "TaxLaw.OrganizationEvidence.compensation_years"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.employee) (TaxLaw.OrganizationEvidence.aggregated)

def «US:5051#7.0» : Site where
  address := ⟨"US:5051", 7, 0⟩
  digest := "a0b37aeb55a1443a1049ab8cf81ba65ce12a6c184a4fad5eb2f2302dbf394356"
  locator := "US:5051/a/2/B"
  words := "The Secretary may prescribe such regulations as may be necessary to prevent the reduced rates provided in this paragraph from benefiting any person who produces more than 2,000,000 barrels of beer during a calendar year."
  message := "Regulatory controls and measurement"
  sample := "credits-us-5051"
  replay := 12355
  basis := "汇总集团生产量及各厂分配额，按先移出先用额度规则计算小厂 60,000 桶、一般 600 万桶优惠和余额。总产量超过 200 万桶时小厂档退出。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5051/", "https://www.ttb.gov/regulated-commodities/beverage-alcohol/cbma/craft-beverage-modernization-and-tax-reform-cbmtra"]
  lemma := "TaxLaw.ReviewCorporate.group_members_can_exhaust_small_rate"
  rule := TaxLaw.ReviewCorporate.productionLimit

def «US:5051#8.0» : Site where
  address := ⟨"US:5051", 8, 0⟩
  digest := "a0b37aeb55a1443a1049ab8cf81ba65ce12a6c184a4fad5eb2f2302dbf394356"
  locator := "US:5051/a/3"
  words := "Where the Secretary or his delegate finds that the revenue will not be endangered thereby, he may by regulations prescribe tolerances for barrels and fractional parts of barrels, and, if such tolerances are prescribed, no assessment shall be made and no tax shall be collected for any excess in any case where the contents of a barrel or a fractional part of a barrel are within the limit of the applicable tolerance prescribed."
  message := "Regulatory controls and measurement"
  sample := "credits-us-5051"
  replay := 12355
  basis := "按 27 CFR §25.156 判定认可规格及每桶 2% 容差，超出时按全部实测数量计税。逐项保留五位小数，一日汇总至两位。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5051/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec25-156.pdf"]
  lemma := "TaxLaw.ReviewCorporate.single_keg_and_daily_rounding"
  rule := TaxLaw.ReviewCorporate.barrelTolerance

def «US:5064#13.0» : Site where
  address := ⟨"US:5064", 13, 0⟩
  digest := "450398fbfdb40f5792651bd8e158df7c1f92af2c13fcc5442ccf5da788118b0e"
  locator := "US:5064/b/4"
  words := "Claims under this section shall be filed under such regulations as the Secretary shall prescribe."
  message := "Prescribed claim"
  sample := "credits-us-5064"
  replay := 12370
  basis := "按 §5064 及 TTB 灾损申报规则检查 Form 5620.8、税费和未获补偿凭据、普通灾损 250 美元门槛及总统公告。结合 §7503 核定最后申报日，分别列出消费税与另报海关的关税。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5064/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.ttb.gov/public-information/when-disaster-strikes", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol2/pdf/CFR-2025-title27-vol2-part70.pdf#page=97"]
  lemma := "TaxLaw.ReviewCorporate.disaster_deadline_and_insurance"
  rule := TaxLaw.ReviewCorporate.disasterEvidence

def «US:507#10.0» : Site where
  address := ⟨"US:507", 10, 0⟩
  digest := "2347cd5f56d90c51f5763d00037b1c3f0b2eb027122ad916a363f38f5dcce5e8"
  locator := "US:507/b/1"
  words := "If an organization gives notice under subparagraph (B)(ii) of the commencement of a 60-month period and such organization fails to meet the requirements of paragraph (1), (2), or (3) of section 509(a) for the entire 60-month period, this part and chapter 42 shall not apply to such organization for any taxable year within such 60-month period for which it does meet such requirements."
  message := "Verify years actually qualified if sixty-month operation fails"
  sample := "credits-us-507"
  replay := 13573
  basis := "已通知的 60 个月跨五个完整纳税年度。整段失败时逐年认定 Part II 和第 42 章的豁免。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section507&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section509&num=0&edition=prelim"]
  lemma := "TaxLaw.FoundationEvidence.partial_failure"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.FoundationEvidence.failedAttempt) (TaxLaw.FoundationEvidence.fiveYears)

def «US:507#31.0» : Site where
  address := ⟨"US:507", 31, 0⟩
  digest := "2347cd5f56d90c51f5763d00037b1c3f0b2eb027122ad916a363f38f5dcce5e8"
  locator := "US:507/d/3"
  words := "For purposes of this section, the determination as to whether and to what extent there would have been any increase in tax shall be made in accordance with regulations prescribed by the Secretary."
  message := "Verify adjusted asset valuation dates under 507(e) and tax timing"
  sample := "credits-us-507"
  replay := 13573
  basis := "另用 §507(a) 终止例子。核对两次估值及负债，累计贡献人、本身及承继税益和利息，核验资产转让的视同征税日。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section507&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol9/pdf/CFR-2025-title26-vol9-sec1-507-5.pdf", "https://www.govinfo.gov/content/pkg/CFR-2024-title26-vol9/pdf/CFR-2024-title26-vol9-sec1-507-7.pdf"]
  lemma := "TaxLaw.FoundationEvidence.first_day_and_cap"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.FoundationEvidence.valuation) (TaxLaw.FoundationEvidence.voluntary)

def «US:507#33.0» : Site where
  address := ⟨"US:507", 33, 0⟩
  digest := "2347cd5f56d90c51f5763d00037b1c3f0b2eb027122ad916a363f38f5dcce5e8"
  locator := "US:507/f"
  words := "For purposes of determining liability for the tax imposed by subsection (c) in the case of assets transferred by the private foundation, such tax shall be deemed to have been imposed on the first day on which action is taken by the organization which culminates in its ceasing to be a private foundation."
  message := "Verify adjusted asset valuation dates under 507(e) and tax timing"
  sample := "credits-us-507"
  replay := 13573
  basis := "另用 §507(a) 终止例子。核对两次估值及负债，累计贡献人、本身及承继税益和利息，核验资产转让的视同征税日。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section507&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol9/pdf/CFR-2025-title26-vol9-sec1-507-5.pdf", "https://www.govinfo.gov/content/pkg/CFR-2024-title26-vol9/pdf/CFR-2024-title26-vol9-sec1-507-7.pdf"]
  lemma := "TaxLaw.FoundationEvidence.first_day_and_cap"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.FoundationEvidence.valuation) (TaxLaw.FoundationEvidence.voluntary)

def «US:509#6.0» : Site where
  address := ⟨"US:509", 6, 0⟩
  digest := "36942c59388be6589883844fedfae6cebc0b3969a19545efe93967515e6a211f"
  locator := "US:509/a/2/A"
  words := "from persons other than disqualified persons (as defined in section 4946) with respect to the organization, from governmental units described in section 170(c)(1), or from organizations described in section 170(b)(1)(A) (other than in clauses (vii) and (viii)), and"
  message := "Apply disqualified-source exclusions to support"
  sample := "credits-us-509"
  replay := 13575
  basis := "按付款人或政府机构分组。适用 §4946 的排除和经营收入上限，保留总支持额的分母。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section509&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section4946&num=0&edition=prelim", "https://www.irs.gov/instructions/i990sa"]
  lemma := "TaxLaw.OrganizationEvidence.manager_and_receipts_cap"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.sources) (TaxLaw.OrganizationEvidence.publicReceipts)

def «US:5101#2.0» : Site where
  address := ⟨"US:5101", 2, 0⟩
  digest := "dfa2263aaea29d26336baa4a4fbf9a04108ceaa741b41482a890194f0a163de3"
  locator := "US:5101/b/1"
  words := "For penalty and forfeiture for failure to give notice of manufacture, or for setting up a still without first giving notice, when required by the Secretary, see sections 5615(2) and 5687."
  message := "5615(2) and 5687"
  sample := "credits-us-5101"
  replay := 12384
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5101/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5615/", "https://uscode.house.gov/us/usc/119-142/t26/s5687/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5615/2", "US:5687"]

def «US:5101#3.0» : Site where
  address := ⟨"US:5101", 3, 0⟩
  digest := "dfa2263aaea29d26336baa4a4fbf9a04108ceaa741b41482a890194f0a163de3"
  locator := "US:5101/b/2"
  words := "For penalty and forfeiture for failure to register still or distilling apparatus when set up, see section 5601(a)(1) and 5615(1)."
  message := "5601(a)(1) and 5615(1)"
  sample := "credits-us-5101"
  replay := 12384
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5101/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/", "https://uscode.house.gov/us/usc/119-142/t26/s5615/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/1", "US:5615/1"]

def «US:5121#8.0» : Site where
  address := ⟨"US:5121", 8, 0⟩
  digest := "8add1a7e6b8495788a7e4d4944b181e20f1ac56bedd3f01a18b43f51644e5e5a"
  locator := "US:5121/d/1"
  words := "For provisions requiring proprietors of distilled spirits plants to keep records and submit reports of receipts and dispositions of distilled spirits, see section 5207."
  message := "5207"
  sample := "credits-us-5121"
  replay := 12399
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5121/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5207/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5207"]

def «US:5121#9.0» : Site where
  address := ⟨"US:5121", 9, 0⟩
  digest := "8add1a7e6b8495788a7e4d4944b181e20f1ac56bedd3f01a18b43f51644e5e5a"
  locator := "US:5121/d/2"
  words := "For penalty for violation of subsection (a), see section 5603."
  message := "5603"
  sample := "credits-us-5121"
  replay := 12399
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5121/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5603/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5603"]

def «US:5121#10.0» : Site where
  address := ⟨"US:5121", 10, 0⟩
  digest := "8add1a7e6b8495788a7e4d4944b181e20f1ac56bedd3f01a18b43f51644e5e5a"
  locator := "US:5121/d/3"
  words := "For provisions relating to the preservation and inspection of records, and entry of premises for inspection, see section 5123."
  message := "5123"
  sample := "credits-us-5121"
  replay := 12399
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5121/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5123/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5123"]

def «US:5122#7.0» : Site where
  address := ⟨"US:5122", 7, 0⟩
  digest := "e71a30ce67d11f733205890761f68ba63c397e07a0750a6939b247744b07658c"
  locator := "US:5122/d"
  words := "For provisions relating to the preservation and inspection of records, and entry of premises for inspection, see section 5123."
  message := "5123"
  sample := "credits-us-5122"
  replay := 12400
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5122/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5123/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5123"]

def «US:5131#1.0» : Site where
  address := ⟨"US:5131", 1, 0⟩
  digest := "c230cdde05f4b00764e47dd9c6cd8934a87a4e947592f2a42c1b356a09e1311c"
  locator := "US:5131/b"
  words := "For provisions relating to containers of distilled spirits, see section 5206."
  message := "5206"
  sample := "credits-us-5131"
  replay := 12402
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5131/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5206/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5206"]

def «US:514#107.0» : Site where
  address := ⟨"US:514", 107, 0⟩
  digest := "1d435f25beca60dc476215984a9448faa3e91dc6a41276141231520409c6c1cb"
  locator := "US:514/e"
  words := "Where debt-financed property is held for purposes described in subsection (b)(1)(A), (B), (C), or (D) as well as for other purposes, proper allocation shall be made with respect to basis, indebtedness, and income and deductions. The allocations required by this section shall be made in accordance with regulations prescribed by the Secretary to the extent proper to carry out the purposes of this section."
  message := "Allocate debt, basis, gross and straight-line deductions to unrelated use"
  sample := "credits-us-514"
  replay := 13581
  basis := "分别分摊税基、债务、收入及含直线折旧的直接扣除项。核验 85% 豁免用途边界和债务比率上限。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section514&num=0&edition=prelim", "https://www.irs.gov/publications/p598"]
  lemma := "TaxLaw.OrganizationEvidence.exempt_use_threshold"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.OrganizationEvidence.property) (TaxLaw.OrganizationEvidence.building)

def «US:5171#8.0» : Site where
  address := ⟨"US:5171", 8, 0⟩
  digest := "5b1437cd35ffe2752da8ccb2dfb835ad5d2d8325c83533ac4e287b70c7e90447"
  locator := "US:5171/e/1"
  words := "For penalty for failure of a distiller or processor to file application for registration as required by this section, see section 5601(a)(2)."
  message := "5601(a)(2)"
  sample := "credits-us-5171"
  replay := 12385
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5171/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/2"]

def «US:5171#9.0» : Site where
  address := ⟨"US:5171", 9, 0⟩
  digest := "5b1437cd35ffe2752da8ccb2dfb835ad5d2d8325c83533ac4e287b70c7e90447"
  locator := "US:5171/e/2"
  words := "For penalty for the filing of a false application by a distiller, warehouseman, or processor of distilled spirits, see section 5601(a)(3)."
  message := "5601(a)(3)"
  sample := "credits-us-5171"
  replay := 12385
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5171/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/3"]

def «US:5177#1.0» : Site where
  address := ⟨"US:5177", 1, 0⟩
  digest := "6a63c917ca37ab242dcdee906ac14776c085998a9068e88f16e6900c565d0344"
  locator := "US:5177/b/1"
  words := "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."
  message := "9303 of title 31 , United States Code"
  sample := "credits-us-5177"
  replay := 12389
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5177/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t31/s9303/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["31 USC 9303"]

def «US:5177#2.0» : Site where
  address := ⟨"US:5177", 2, 0⟩
  digest := "6a63c917ca37ab242dcdee906ac14776c085998a9068e88f16e6900c565d0344"
  locator := "US:5177/b/2"
  words := "For penalty and forfeiture for failure or refusal to give bond, or for giving false, forged, or fraudulent bond, or carrying on the business of a distiller without giving bond, see sections 5601(a)(4), 5601(a)(5), 5601(b), and 5615(3)."
  message := "5601(a)(4), 5601(a)(5), 5601(b), and 5615(3)"
  sample := "credits-us-5177"
  replay := 12389
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5177/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/", "https://uscode.house.gov/us/usc/119-142/t26/s5615/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/4", "US:5601/a/5", "US:5601/b", "US:5615/3"]

def «US:5178#2.0» : Site where
  address := ⟨"US:5178", 2, 0⟩
  digest := "46297ff52610509a1d055b11154a1606496e1b282cec7276da4510d45ecce73e"
  locator := "US:5178/a/1/C"
  words := "Notwithstanding any other provision of this chapter relating to distilled spirits plants the Secretary may approve the location, construction, arrangement, and method of operation of any establishment which was qualified to operate on the date preceding the effective date of this section if he deems that such location, construction, arrangement, and method of operation will afford adequate security to the revenue."
  message := "Secretary permitted exceptions"
  sample := "credits-us-5178"
  replay := 12390
  basis := "由修订法生效日及财政部 1959 年历史规章确认基准日为 1959-06-30。按资质有效区间、财政安全认定和是否已批准，判定既有场所的例外。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5178/", "https://www.govinfo.gov/content/pkg/FR-1959-06-12/pdf/FR-1959-06-12.pdf#page=25", "https://www.govinfo.gov/content/pkg/USCODE-2020-title26/html/USCODE-2020-title26-subtitleE-chap51-subchapA-partI-subpartA-sec5001.htm"]
  lemma := "TaxLaw.ReviewCorporate.prior_date_security_and_discretion"
  rule := TaxLaw.ReviewCorporate.priorQualifications

def «US:5178#12.0» : Site where
  address := ⟨"US:5178", 12, 0⟩
  digest := "46297ff52610509a1d055b11154a1606496e1b282cec7276da4510d45ecce73e"
  locator := "US:5178/c/1"
  words := "For provisions authorizing the Secretary to require installation of meters, tanks, and other apparatus, see section 5552."
  message := "5552"
  sample := "credits-us-5178"
  replay := 12390
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5178/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5552/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5552"]

def «US:5178#13.0» : Site where
  address := ⟨"US:5178", 13, 0⟩
  digest := "46297ff52610509a1d055b11154a1606496e1b282cec7276da4510d45ecce73e"
  locator := "US:5178/c/2"
  words := "For penalty for distilling on prohibited premises, see section 5601(a)(6)."
  message := "5601(a)(6)"
  sample := "credits-us-5178"
  replay := 12390
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5178/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/6"]

def «US:5178#14.0» : Site where
  address := ⟨"US:5178", 14, 0⟩
  digest := "46297ff52610509a1d055b11154a1606496e1b282cec7276da4510d45ecce73e"
  locator := "US:5178/c/3"
  words := "For provisions relating to the bottling of distilled spirits labeled as alcohol, see section 5235."
  message := "5235"
  sample := "credits-us-5178"
  replay := 12390
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5178/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5235/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5235"]

def «US:5178#15.0» : Site where
  address := ⟨"US:5178", 15, 0⟩
  digest := "46297ff52610509a1d055b11154a1606496e1b282cec7276da4510d45ecce73e"
  locator := "US:5178/c/4"
  words := "For provisions relating to the unauthorized use of distilled spirits in any manufacturing process, see section 5601(a)(9)."
  message := "5601(a)(9)"
  sample := "credits-us-5178"
  replay := 12390
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5178/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/9"]

def «US:5179#1.0» : Site where
  address := ⟨"US:5179", 1, 0⟩
  digest := "3c1c2206a522e5425510c6c0b37a8a2f2887777618310f012cdc0274bb00154c"
  locator := "US:5179/b/1"
  words := "For penalty and forfeiture provisions relating to unregistered stills, see sections 5601(a)(1) and 5615(1)."
  message := "5601(a)(1) and 5615(1)"
  sample := "credits-us-5179"
  replay := 12391
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5179/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5601/", "https://uscode.house.gov/us/usc/119-142/t26/s5615/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5601/a/1", "US:5615/1"]

def «US:5179#2.0» : Site where
  address := ⟨"US:5179", 2, 0⟩
  digest := "3c1c2206a522e5425510c6c0b37a8a2f2887777618310f012cdc0274bb00154c"
  locator := "US:5179/b/2"
  words := "For provisions requiring notification to set up a still, boiler, or other vessel for distilling, see section 5101(a)(2)."
  message := "5101(a)(2)"
  sample := "credits-us-5179"
  replay := 12391
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5179/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5101/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5101/a/2"]

def «US:5180#1.0» : Site where
  address := ⟨"US:5180", 1, 0⟩
  digest := "f538c0f979721c3e8ffc8ba31f52c4bc5bb77c314fea924e898aae7456c81d05"
  locator := "US:5180/b"
  words := "For penalty and forfeiture relating to failure to post sign or improperly posting such sign, see section 5681."
  message := "5681"
  sample := "credits-us-5180"
  replay := 12392
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5180/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5681/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5681"]

def «US:5203#4.0» : Site where
  address := ⟨"US:5203", 4, 0⟩
  digest := "e3a552efc9e9b72d73b2abc2bc840c4d1eb11a08e2529f824743a9beafe0bfe8"
  locator := "US:5203/e"
  words := "For penalty for violation of this section, see section 5687."
  message := "5687"
  sample := "credits-us-5203"
  replay := 12407
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5203/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5687/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5687"]

def «US:5206#5.0» : Site where
  address := ⟨"US:5206", 5, 0⟩
  digest := "06e982fb0a00e9d94c2db9f2b453ee09e4ff092e7a4e39c3ce1d05755f23b760"
  locator := "US:5206/f/1"
  words := "For other provisions relating to regulation of containers of distilled spirits, see section 5301."
  message := "5301"
  sample := "credits-us-5206"
  replay := 12404
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5206/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5301/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5301"]

def «US:5206#6.0» : Site where
  address := ⟨"US:5206", 6, 0⟩
  digest := "06e982fb0a00e9d94c2db9f2b453ee09e4ff092e7a4e39c3ce1d05755f23b760"
  locator := "US:5206/f/2"
  words := "For provisions relating to labeling containers of distilled spirits of one gallon or less for nonindustrial uses, see section 105(e) of the Federal Alcohol Administration Act ( 27 U.S.C. 205(e) )."
  message := "105(e) of the Federal Alcohol Administration Act ( 27 U.S.C. 205(e) )"
  sample := "credits-us-5206"
  replay := 12404
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5206/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t27/s205/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["27 USC 205(e)"]

def «US:5206#7.0» : Site where
  address := ⟨"US:5206", 7, 0⟩
  digest := "06e982fb0a00e9d94c2db9f2b453ee09e4ff092e7a4e39c3ce1d05755f23b760"
  locator := "US:5206/f/3"
  words := "For provisions relating to the marking and branding of containers of distilled spirits by proprietors, see section 5204(c)."
  message := "5204(c)"
  sample := "credits-us-5206"
  replay := 12404
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5206/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5204/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5204/c"]

def «US:5206#8.0» : Site where
  address := ⟨"US:5206", 8, 0⟩
  digest := "06e982fb0a00e9d94c2db9f2b453ee09e4ff092e7a4e39c3ce1d05755f23b760"
  locator := "US:5206/f/4"
  words := "For penalties and forfeitures relating to marks and brands, see sections 5604 and 5613."
  message := "5604 and 5613"
  sample := "credits-us-5206"
  replay := 12404
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5206/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5604/", "https://uscode.house.gov/us/usc/119-142/t26/s5613/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5604", "US:5613"]

def «US:5207#20.0» : Site where
  address := ⟨"US:5207", 20, 0⟩
  digest := "ce4e59d768741fdfcd7f7523df2afcff9ecb6453a7113ac64d83f3c0b55208da"
  locator := "US:5207/d"
  words := "For penalty and forfeiture for refusal or neglect to keep records required under this section, or for false entries therein, see sections 5603 and 5615(5)."
  message := "5603 and 5615(5)"
  sample := "credits-us-5207"
  replay := 12409
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5207/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5603/", "https://uscode.house.gov/us/usc/119-142/t26/s5615/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5603", "US:5615/5"]

def «US:5214#22.0» : Site where
  address := ⟨"US:5214", 22, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/1"
  words := "For provisions relating to denaturation, see sections 5241 and 5242."
  message := "5241 and 5242"
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5241/", "https://uscode.house.gov/us/usc/119-142/t26/s5242/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5241", "US:5242"]

def «US:5214#23.0» : Site where
  address := ⟨"US:5214", 23, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/2"
  words := "For provisions requiring permit for users of distilled spirits withdrawn free of tax and for users of specially denatured distilled spirits, see section 5271."
  message := "5271"
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5271/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5271"]

def «US:5214#24.0» : Site where
  address := ⟨"US:5214", 24, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/3"
  words := "For provisions relating to withdrawal of distilled spirits without payment of tax for use of certain vessels and aircraft, as authorized by law, see 19 U.S.C. 1309 ."
  message := "19 U.S.C. 1309 "
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t19/s1309/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["19 USC 1309"]

def «US:5214#25.0» : Site where
  address := ⟨"US:5214", 25, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/4"
  words := "For provisions relating to withdrawal of distilled spirits without payment of tax for manufacture in manufacturing bonded warehouse, see 19 U.S.C. 1311 ."
  message := "19 U.S.C. 1311 "
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t19/s1311/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["19 USC 1311"]

def «US:5214#26.0» : Site where
  address := ⟨"US:5214", 26, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/5"
  words := "For provisions relating to foreign-trade zones, see 19 U.S.C. 81c ."
  message := "19 U.S.C. 81c "
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t19/s81c/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["19 USC 81c"]

def «US:5214#27.0» : Site where
  address := ⟨"US:5214", 27, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/6"
  words := "For provisions authorizing regulations for withdrawal of distilled spirits free of tax for use of the United States, see section 7510."
  message := "7510"
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7510/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7510"]

def «US:5214#28.0» : Site where
  address := ⟨"US:5214", 28, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/7"
  words := "For provisions authorizing removal of distillates to bonded wine cellars for use in the production of distilling material, see section 5373(c)."
  message := "5373(c)"
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5373/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5373/c"]

def «US:5214#29.0» : Site where
  address := ⟨"US:5214", 29, 0⟩
  digest := "01ffa798905bc22f0c5236a2b7f7c386fcb31ade902b47bab03751f13b4b81ad"
  locator := "US:5214/b/8"
  words := "For provisions relating to distilled spirits for use of foreign embassies, legations, etc., see section 5066."
  message := "5066"
  sample := "credits-us-5214"
  replay := 12363
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5214/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5066/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5066"]

def «US:5271#24.0» : Site where
  address := ⟨"US:5271", 24, 0⟩
  digest := "b4c3e164c504c5c9cae24ac8ffc0d3d8d4553c7bfee91beefc78ac53ff462c35"
  locator := "US:5271/h"
  words := "The Secretary shall prescribe all necessary regulations relating to issuance, denial, suspension, or revocation, of permits under this section, and for the disposition of distilled spirits (including specially denatured distilled spirits) procured under permit pursuant to this section which remain unused when such permit is no longer in effect."
  message := "Issuance and appeals by regulation"
  sample := "credits-us-5271"
  replay := 12419
  basis := "按许可类别、听证及通知核定拒发、暂停或撤销的权限。未用存量处置义务仅按相应许可状态适用。27 CFR §§20.233、22.153 规定撤销后 60 日的限目的持有期。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5271/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-part20.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec22-134.pdf#page=1", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol2/pdf/CFR-2025-title27-vol2-part71.pdf#page=11"]
  lemma := "TaxLaw.ReviewCorporate.anniversary_notice_and_unused_inventory"
  rule := TaxLaw.ReviewCorporate.industrialPermit

def «US:5273#5.0» : Site where
  address := ⟨"US:5273", 5, 0⟩
  digest := "b8fcbbf0acfcce26c97bca67976faaaee553929418e420ef0a9827c9403e079a"
  locator := "US:5273/e/1"
  words := "For penalty and forfeiture for unlawful use or concealment of denatured distilled spirits, see section 5607."
  message := "5607"
  sample := "credits-us-5273"
  replay := 12421
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5273/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5607/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5607"]

def «US:5273#6.0» : Site where
  address := ⟨"US:5273", 6, 0⟩
  digest := "b8fcbbf0acfcce26c97bca67976faaaee553929418e420ef0a9827c9403e079a"
  locator := "US:5273/e/2"
  words := "For applicability of all provisions of law relating to distilled spirits that are not denatured, including those requiring payment of tax, to denatured distilled spirits or articles produced, withdrawn, sold, transported, or used in violation of law or regulations, see section 5001(a)(5)."
  message := "5001(a)(5)"
  sample := "credits-us-5273"
  replay := 12421
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5273/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5001/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5001/a/5"]

def «US:5273#7.0» : Site where
  address := ⟨"US:5273", 7, 0⟩
  digest := "b8fcbbf0acfcce26c97bca67976faaaee553929418e420ef0a9827c9403e079a"
  locator := "US:5273/e/3"
  words := "For definition of “articles”, see section 5002(a)(14)."
  message := "5002(a)(14)"
  sample := "credits-us-5273"
  replay := 12421
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5273/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5002/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5002/a/14"]

def «US:5291#1.0» : Site where
  address := ⟨"US:5291", 1, 0⟩
  digest := "50dcbf4d8ffd0cfef176a4c027b15ec37055211916c0943432be09d380ae88c3"
  locator := "US:5291/b/1"
  words := "For the definition of distilled spirits, see section 5002(a)(8)."
  message := "5002(a)(8)"
  sample := "credits-us-5291"
  replay := 12422
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5291/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5002/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5002/a/8"]

def «US:5291#2.0» : Site where
  address := ⟨"US:5291", 2, 0⟩
  digest := "50dcbf4d8ffd0cfef176a4c027b15ec37055211916c0943432be09d380ae88c3"
  locator := "US:5291/b/2"
  words := "For the definition of articles, see section 5002(a)(14)."
  message := "5002(a)(14)"
  sample := "credits-us-5291"
  replay := 12422
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5291/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5002/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5002/a/14"]

def «US:5291#3.0» : Site where
  address := ⟨"US:5291", 3, 0⟩
  digest := "50dcbf4d8ffd0cfef176a4c027b15ec37055211916c0943432be09d380ae88c3"
  locator := "US:5291/b/3"
  words := "For penalty for violation of subsection (a), see section 5605."
  message := "5605"
  sample := "credits-us-5291"
  replay := 12422
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5291/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5605/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5605"]

def «US:5301#12.0» : Site where
  address := ⟨"US:5301", 12, 0⟩
  digest := "4ca6c094a0397aba064f69c0d7e6189c6a3eff102036f6ae619963aa300f103c"
  locator := "US:5301/e"
  words := "For penalty for violation of this section, see section 5606."
  message := "5606"
  sample := "credits-us-5301"
  replay := 12405
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5301/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5606/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5606"]

def «US:5382#22.0» : Site where
  address := ⟨"US:5382", 22, 0⟩
  digest := "f9259f74d0eb55dc1260f8398b47e56d6545c1b0d262f4a5fe39f206c15a66ca"
  locator := "US:5382/c"
  words := "The Secretary may by regulations prescribe limitations on the preparation and use of clarifying, stabilizing, preserving, fermenting, and corrective methods or materials, to the extent that such preparation or use is not acceptable in good commercial practice."
  message := "Maximum amounts by regulation"
  sample := "credits-us-5382"
  replay := 12545
  basis := "核对商业惯例、主管机关禁止规则、认可上限和个别批准，必要时要求补查具体适用的限制。执行 §5382(a) 的既有惯例和 2004 年后进口证明规则，并接回原葡萄酒税类。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5382/", "https://www.ttb.gov/wine/wine_treating_materials.shtml", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol1/pdf/CFR-2025-title27-vol1-sec24-246.pdf#page=1"]
  lemma := "TaxLaw.ReviewCorporate.regulation_limits_customary_treatment"
  rule := TaxLaw.ReviewCorporate.commercialStandard

def «US:5402#1.0» : Site where
  address := ⟨"US:5402", 1, 0⟩
  digest := "dae520e857de59ff86e36cd4f95b56c96793c72f309d40d01ef91c719a8750ad"
  locator := "US:5402/b"
  words := "For definition of brewer, see section 5052(d)."
  message := "5052(d)"
  sample := "credits-us-5402"
  replay := 12396
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5402/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5052/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5052/d"]

def «US:5403#0.0» : Site where
  address := ⟨"US:5403", 0, 0⟩
  digest := "b7943d0b771bceff5daa71ae3a533318fe3a02bc22f4114e7f6c5b0d0b2075ad"
  locator := "US:5403/1"
  words := "For authority of Secretary to disapprove brewers’ bonds, see section 5551."
  message := "5551"
  sample := "credits-us-5403"
  replay := 12397
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5403/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5551/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5551"]

def «US:5403#1.0» : Site where
  address := ⟨"US:5403", 1, 0⟩
  digest := "b7943d0b771bceff5daa71ae3a533318fe3a02bc22f4114e7f6c5b0d0b2075ad"
  locator := "US:5403/2"
  words := "For authority of Secretary to require the installation and use of meters, tanks, and other apparatus, see section 5552."
  message := "5552"
  sample := "credits-us-5403"
  replay := 12397
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5403/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5552/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5552"]

def «US:5403#2.0» : Site where
  address := ⟨"US:5403", 2, 0⟩
  digest := "b7943d0b771bceff5daa71ae3a533318fe3a02bc22f4114e7f6c5b0d0b2075ad"
  locator := "US:5403/3"
  words := "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."
  message := "9303 of title 31 , United States Code"
  sample := "credits-us-5403"
  replay := 12397
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5403/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t31/s9303/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["31 USC 9303"]

def «US:5604#9.0» : Site where
  address := ⟨"US:5604", 9, 0⟩
  digest := "a9b681553ce9cc101c49c28995722dda63fc17fe43fb6c0fd7b608692aaee486"
  locator := "US:5604/b"
  words := "For provisions relating to the authority of internal revenue officers to enforce provisions of this section, see sections 5203, 5557, and 7608."
  message := "Enforcement under §7608"
  sample := "credits-us-5604"
  replay := 12555
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5604/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s5203/", "https://uscode.house.gov/us/usc/119-142/t26/s5557/", "https://uscode.house.gov/us/usc/119-142/t26/s7608/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5203", "US:5557", "US:7608"]

def «US:5684#2.0» : Site where
  address := ⟨"US:5684", 2, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/1"
  words := "For provisions relating to interest in the case of taxes not paid when due, see section 6601."
  message := "6601"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6601"]

def «US:5684#3.0» : Site where
  address := ⟨"US:5684", 3, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/2"
  words := "For penalty for failure to file tax return or pay tax, see section 6651."
  message := "6651"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6651/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6651"]

def «US:5684#4.0» : Site where
  address := ⟨"US:5684", 4, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/3"
  words := "For additional penalties for failure to pay tax, see section 6653."
  message := "6653"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。现行 §6653 限于印花税。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6653/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6653"]

def «US:5684#5.0» : Site where
  address := ⟨"US:5684", 5, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/4"
  words := "For penalty for failure to make deposits or for overstatement of deposits, see section 6656."
  message := "6656"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6656/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6656"]

def «US:5684#6.0» : Site where
  address := ⟨"US:5684", 6, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/5"
  words := "For penalty for attempt to evade or defeat any tax imposed by this title, see section 7201."
  message := "7201"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7201/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7201"]

def «US:5684#7.0» : Site where
  address := ⟨"US:5684", 7, 0⟩
  digest := "d7bfbbd74a19a71025979edbdd23ac642a831933a3fd6d59e52620522835f319"
  locator := "US:5684/c/6"
  words := "For penalty for willful failure to file return, supply information, or pay tax, see section 7203."
  message := "7203"
  sample := "credits-us-5684"
  replay := 12565
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5684/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7203/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7203"]

def «US:5686#1.0» : Site where
  address := ⟨"US:5686", 1, 0⟩
  digest := "725c04f2c061b60c715a672ad21ddd5ba9b4a3b69798040cabb0a7252d7b15ca"
  locator := "US:5686/b"
  words := "For seizure and forfeiture of liquor and property had, possessed, or used in violation of subsection (a), see section 7302."
  message := "§7302"
  sample := "credits-us-5686"
  replay := 12567
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5686/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7302/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7302"]

def «US:5702#22.0» : Site where
  address := ⟨"US:5702", 22, 0⟩
  digest := "41815dd3c91e04aef54d49f5a11dc9c6ddf755506ce55831343e2a2f847b84fe"
  locator := "US:5702/l/3"
  words := "rules similar to the rules of section 4216(b) shall apply."
  message := "§4216(b) constructive price"
  sample := "credits-us-5702"
  replay := 12570
  basis := "对大雪茄重新计算可比批发价与实际价，价格资料缺失时列出需要补齐的事实。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5702/", "https://uscode.house.gov/us/usc/119-142/t26/s4216/", "https://uscode.house.gov/us/usc/119-142/t26/s5701/"]
  lemma := "TaxLaw.ReviewCorporate.actual_price_limits_retail_cigars"
  rule := TaxLaw.ReviewCorporate.comparableCigar

def «US:5703#16.0» : Site where
  address := ⟨"US:5703", 16, 0⟩
  digest := "046a8411536e7ced9802f6149daabcef471650dd9a90438304dbada55d2a0934"
  locator := "US:5703/c"
  words := "The Secretary may authorize Federal Reserve banks, and incorporated banks or trust companies which are depositaries or financial agents of the United States, to receive any tax imposed by this chapter, in such manner, at such times, and under such conditions as he may prescribe; and he shall prescribe the manner, time, and condition under which the receipt of such tax by such banks and trust companies is to be treated as payment for tax purposes."
  message := "Authorized bank receipt"
  sample := "credits-us-5703"
  replay := 12571
  basis := "按 §5703(c) 区分机构是否可获授权及实际付款日。国内生产商电汇以联储收款为准，并核对到期日、营业终了时间与强制电汇门槛。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5703/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol2/pdf/CFR-2025-title27-vol2-part40.pdf"]
  lemma := "TaxLaw.ReviewCorporate.receipt_at_close_and_missing_transfer"
  rule := TaxLaw.ReviewCorporate.tobaccoBank

def «US:5731#7.0» : Site where
  address := ⟨"US:5731", 7, 0⟩
  digest := "55c6092816577a50db3272d00df90186b7236404798ede4f4aa95bead855d139"
  locator := "US:5731/b/3"
  words := "For purposes of paragraph (1), rules similar to the rules of subparagraphs (B) and (C) of section 448(c)(3) shall apply."
  message := "§448(c)(3)(B), (C)"
  sample := "credits-us-5731"
  replay := 12578
  basis := "按 27 CFR §§40.31–32 合计同一纳税人及受控集团收入，减退货折让、短期年化，对独立新业者及严格低于 50 万美元的门槛核定税率。一次测算一处同时开业的各类业务，检查 TTB Form 5630.5t、缴款、执照税及过期凭证。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5731/", "https://uscode.house.gov/us/usc/119-142/t26/s448/", "https://uscode.house.gov/us/usc/119-142/t26/s5061/", "https://uscode.house.gov/us/usc/119-142/t26/s5732/", "https://uscode.house.gov/us/usc/119-142/t26/s5733/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol2/pdf/CFR-2025-title27-vol2-part40.pdf", "https://www.ttb.gov/system/files?file=images%2Fpdfs%2Fforms%2Ff56305t.pdf"]
  lemma := "TaxLaw.ReviewCorporate.excise_limit_and_short_year"
  rule := TaxLaw.ReviewCorporate.tobaccoOccupations

def «US:5732#2.0» : Site where
  address := ⟨"US:5732", 2, 0⟩
  digest := "01acc726bc0320bcf305b32772db640f14f1246a1a0e8ba7500ba9c6a1605c50"
  locator := "US:5732/c/1"
  words := "The special taxes imposed by this subchapter shall be paid on the basis of a return under such regulations as the Secretary shall prescribe."
  message := "Prescribed return"
  sample := "credits-us-5732"
  replay := 12579
  basis := "按 27 CFR §§40.31–32 合计同一纳税人及受控集团收入，减退货折让、短期年化，对独立新业者及严格低于 50 万美元的门槛核定税率。一次测算一处同时开业的各类业务，检查 TTB Form 5630.5t、缴款、执照税及过期凭证。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5732/", "https://uscode.house.gov/us/usc/119-142/t26/s448/", "https://uscode.house.gov/us/usc/119-142/t26/s5061/", "https://uscode.house.gov/us/usc/119-142/t26/s5731/", "https://uscode.house.gov/us/usc/119-142/t26/s5733/", "https://www.govinfo.gov/content/pkg/CFR-2025-title27-vol2/pdf/CFR-2025-title27-vol2-part40.pdf", "https://www.ttb.gov/system/files?file=images%2Fpdfs%2Fforms%2Ff56305t.pdf"]
  lemma := "TaxLaw.ReviewCorporate.occupation_stamp_excludes_prior_period"
  rule := TaxLaw.ReviewCorporate.tobaccoOccupations

def «US:5761#14.0» : Site where
  address := ⟨"US:5761", 14, 0⟩
  digest := "5fdd696026514ab42db9ca154d876101fea7aa47632a7d54ae335ff2e3700172"
  locator := "US:5761/f"
  words := "For penalty for failure to make deposits or for over­statement of deposits, see section 6656."
  message := "§6656"
  sample := "credits-us-5761"
  replay := 12583
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s5761/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6656/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6656"]

def «US:5891#19.0» : Site where
  address := ⟨"US:5891", 19, 0⟩
  digest := "871145d052a1f6955a0fb3eae21c82c90ccb8a401929703f19cdad7864299551"
  locator := "US:5891/c/1/A/i"
  words := "suit or agreement for the periodic payment of damages excludable from the gross income of the recipient under section 104(a)(2), or"
  message := "Periodic damages under 104(a)(2) or compensation under 104(a)(1)"
  sample := "credits-us-5891"
  replay := 12182
  basis := "核验 §104 的身体伤病赔偿或法定工伤补偿、以前扣除的医疗费、§130 固定给付条件和事先批准令，再算受让方的折价税。混合款项须分别列明。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section5891&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section104&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section130&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.104-1", "https://www.irs.gov/publications/p525"]
  lemma := "TaxLaw.ReviewProcedure.prior_medical_and_variable_recovery"
  rule := TaxLaw.ReviewProcedure.recoveryRule false

def «US:5891#20.0» : Site where
  address := ⟨"US:5891", 20, 0⟩
  digest := "871145d052a1f6955a0fb3eae21c82c90ccb8a401929703f19cdad7864299551"
  locator := "US:5891/c/1/A/ii"
  words := "agreement for the periodic payment of compensation under any workers’ compensation law excludable from the gross income of the recipient under section 104(a)(1), and"
  message := "Periodic damages under 104(a)(2) or compensation under 104(a)(1)"
  sample := "credits-us-5891"
  replay := 12182
  basis := "核验 §104 的身体伤病赔偿或法定工伤补偿、以前扣除的医疗费、§130 固定给付条件和事先批准令，再算受让方的折价税。混合款项须分别列明。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section5891&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section104&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section130&num=0&edition=prelim", "https://www.ecfr.gov/current/title-26/section-1.104-1", "https://www.irs.gov/publications/p525"]
  lemma := "TaxLaw.ReviewProcedure.prior_medical_and_variable_recovery"
  rule := TaxLaw.ReviewProcedure.recoveryRule true

def «US:6038A#25.0» : Site where
  address := ⟨"US:6038A", 25, 0⟩
  digest := "9501411353db38b3413727dd7e79e889d907fda9da2f705c01d6bc47537acea7"
  locator := "US:6038A/c/5"
  words := "Section 318 shall apply for purposes of paragraphs (1) and (2), except that—"
  message := "Use special §318 attribution"
  sample := "credits-us-6038a"
  replay := 13289
  basis := "同一天、同一外国股东逐批归算。公司向股东归算改用 10%，向美国主体归算另受 §6038A(c)(5)(B) 限制。按精确表决权或价值分数测试 25%。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6038A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section318&num=0&edition=prelim", "https://www.irs.gov/instructions/i5472"]
  lemma := "TaxLaw.ReportingEvidence.attribution_boundaries"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ReportingEvidence.ownership) (TaxLaw.ReportingEvidence.quarter)

def «US:6038A#26.0» : Site where
  address := ⟨"US:6038A", 26, 0⟩
  digest := "9501411353db38b3413727dd7e79e889d907fda9da2f705c01d6bc47537acea7"
  locator := "US:6038A/c/5/A"
  words := "“10 percent” shall be substituted for “50 percent” in section 318(a)(2)(C), and"
  message := "Use special §318 attribution"
  sample := "credits-us-6038a"
  replay := 13289
  basis := "同一天、同一外国股东逐批归算。公司向股东归算改用 10%，向美国主体归算另受 §6038A(c)(5)(B) 限制。按精确表决权或价值分数测试 25%。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6038A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section318&num=0&edition=prelim", "https://www.irs.gov/instructions/i5472"]
  lemma := "TaxLaw.ReportingEvidence.attribution_boundaries"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ReportingEvidence.ownership) (TaxLaw.ReportingEvidence.quarter)

def «US:6038A#27.0» : Site where
  address := ⟨"US:6038A", 27, 0⟩
  digest := "9501411353db38b3413727dd7e79e889d907fda9da2f705c01d6bc47537acea7"
  locator := "US:6038A/c/5/B"
  words := "subparagraphs (A), (B), and (C) of section 318(a)(3) shall not be applied so as to consider a United States person as owning stock which is owned by a person who is not a United States person."
  message := "Use special §318 attribution"
  sample := "credits-us-6038a"
  replay := 13289
  basis := "同一天、同一外国股东逐批归算。公司向股东归算改用 10%，向美国主体归算另受 §6038A(c)(5)(B) 限制。按精确表决权或价值分数测试 25%。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6038A&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section318&num=0&edition=prelim", "https://www.irs.gov/instructions/i5472"]
  lemma := "TaxLaw.ReportingEvidence.attribution_boundaries"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ReportingEvidence.ownership) (TaxLaw.ReportingEvidence.quarter)

def «US:6038D#22.0» : Site where
  address := ⟨"US:6038D", 22, 0⟩
  digest := "4254370a48164c6295e14db51568a8584112c2dcdaf71ab19387b17bf2d7db0f"
  locator := "US:6038D/h"
  words := "The Secretary shall prescribe such regulations or other guidance as may be necessary or appropriate to carry out the purposes of this section, including regulations or other guidance which provide appropriate exceptions from the application of this section in the case of—"
  message := "Review assets reported on other forms"
  sample := "credits-us-6038d"
  replay := 13292
  basis := "检验同年度的其他申报、境外设保人信托双表、联合申报通知和 8938 第 IV 部分。个人和指定境内实体的门槛计值不同。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6038D&num=0&edition=prelim", "https://www.irs.gov/instructions/i8938"]
  lemma := "TaxLaw.ReportingEvidence.entity_and_individual_threshold"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ReportingEvidence.assets) (TaxLaw.ReportingEvidence.joint)

def «US:6038D#23.0» : Site where
  address := ⟨"US:6038D", 23, 0⟩
  digest := "4254370a48164c6295e14db51568a8584112c2dcdaf71ab19387b17bf2d7db0f"
  locator := "US:6038D/h/1"
  words := "classes of assets identified by the Secretary, including any assets with respect to which the Secretary determines that disclosure under this section would be duplicative of other disclosures,"
  message := "Review assets reported on other forms"
  sample := "credits-us-6038d"
  replay := 13292
  basis := "检验同年度的其他申报、境外设保人信托双表、联合申报通知和 8938 第 IV 部分。个人和指定境内实体的门槛计值不同。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6038D&num=0&edition=prelim", "https://www.irs.gov/instructions/i8938"]
  lemma := "TaxLaw.ReportingEvidence.entity_and_individual_threshold"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.ReportingEvidence.assets) (TaxLaw.ReportingEvidence.joint)

def «US:6039K#30.0» : Site where
  address := ⟨"US:6039K", 30, 0⟩
  digest := "38f1aa4c6e152df9a9c21f08e156932b9a653a2eb0eb36c1b5c464d2d9a19cea"
  locator := "US:6039K/d"
  words := "For purposes of this section—"
  message := "Subchapter Z"
  sample := "credits-us-6039k"
  replay := 12644
  basis := "按基金认证月确定中期和期末，逐笔核资格与资产份额，计算两个比例的平均数。已认证基金未达投资目标仍须报告。按就业资料计算全职等值人数，另列 2026 年 10 月拟议规章的按月计算结果。原例今年报须次年提交，依公布的 §6726 档位计罚。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6039K/", "https://uscode.house.gov/us/usc/t26/s1400Z-2/", "https://uscode.house.gov/us/usc/t26/s1400Z-1/", "https://uscode.house.gov/us/usc/119-142/t26/s1397C/", "https://uscode.house.gov/us/usc/119-142/t26/s6726/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://www.irs.gov/irb/2026-28_irb", "https://www.irs.gov/irb/2026-43_irb", "https://www.irs.gov/instructions/i8996", "https://www.irs.gov/pub/irs-drop/rp-25-32.pdf", "https://www.irs.gov/pub/irs-drop/rp-26-35.pdf"]
  lemma := "TaxLaw.ReviewCorporate.investment_failure_still_reported"
  rule := TaxLaw.ReviewCorporate.opportunityReview

def «US:6039K#31.0» : Site where
  address := ⟨"US:6039K", 31, 0⟩
  digest := "38f1aa4c6e152df9a9c21f08e156932b9a653a2eb0eb36c1b5c464d2d9a19cea"
  locator := "US:6039K/d/1"
  words := "Any term used in this section which is also used in subchapter Z of chapter 1 shall have the meaning given such term under such subchapter."
  message := "Subchapter Z"
  sample := "credits-us-6039k"
  replay := 12644
  basis := "适用 Subchapter Z 的资格，核对公司或合伙、现金原始发行、经营占期、禁止赎回和直接资产使用。2027 年新增投资按新区起始日期，旧区按 Notice 2026-40 的书面计划和正常置换例外。乡村测算以指定辖区为输入，沿用既有 70% 用途和 90% 持有期标准解释 substantially all。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6039K/", "https://uscode.house.gov/us/usc/t26/s1400Z-2/", "https://uscode.house.gov/us/usc/t26/s1400Z-1/", "https://uscode.house.gov/us/usc/119-142/t26/s1397C/", "https://uscode.house.gov/us/usc/119-142/t26/s6726/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://www.irs.gov/irb/2026-28_irb", "https://www.irs.gov/irb/2026-43_irb", "https://www.irs.gov/instructions/i8996", "https://www.irs.gov/pub/irs-drop/rp-25-32.pdf", "https://www.irs.gov/pub/irs-drop/rp-26-35.pdf"]
  lemma := "TaxLaw.ReviewCorporate.legacy_stock_and_2027_transition"
  rule := TaxLaw.ReviewCorporate.opportunityReview

def «US:6039L#5.0» : Site where
  address := ⟨"US:6039L", 5, 0⟩
  digest := "cd415282547bf7c7256181c975091475bc76ad1d6c0f755ed9853c58a13a4303"
  locator := "US:6039L/c"
  words := "Any term used in this section which is also used in subchapter Z of chapter 1 shall have the meaning given such term under such subchapter."
  message := "Subchapter Z"
  sample := "credits-us-6039l"
  replay := 12645
  basis := "对同一基金投资和业务核对有形资产、区内营业收入、无形资产、金融资产和禁营事项。合格业务依 §6039L(b) 为基金本身业务或通过合格股票、合伙份额连接时提供书面资料。另列 2026 年拟议规章对独立被投公司的口径。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6039L/", "https://uscode.house.gov/us/usc/119-142/t26/s6039K/", "https://uscode.house.gov/us/usc/t26/s1400Z-2/", "https://uscode.house.gov/us/usc/t26/s1400Z-1/", "https://uscode.house.gov/us/usc/119-142/t26/s1397C/", "https://uscode.house.gov/us/usc/119-142/t26/s6726/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://www.irs.gov/irb/2026-28_irb", "https://www.irs.gov/irb/2026-43_irb", "https://www.irs.gov/instructions/i8996", "https://www.irs.gov/pub/irs-drop/rp-25-32.pdf", "https://www.irs.gov/pub/irs-drop/rp-26-35.pdf"]
  lemma := "TaxLaw.ReviewCorporate.direct_and_indirect_statement"
  rule := TaxLaw.ReviewCorporate.opportunityReview

def «US:6040#0.0» : Site where
  address := ⟨"US:6040", 0, 0⟩
  digest := "180aa948c692b515d7ded7c6a4e93977179da8abb73d5ac2237f420519c67f10"
  locator := "US:6040/1"
  words := "For the notice required of persons acting in a fiduciary capacity for taxpayers or for transferees, see sections 6212, 6901(g), and 6903."
  message := "6212, 6901(g), and 6903"
  sample := "credits-us-6040"
  replay := 13301
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6040&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6212", "US:6901/g", "US:6903"]

def «US:6057#22.0» : Site where
  address := ⟨"US:6057", 22, 0⟩
  digest := "95cd8f8eff67dbf2370005289d641879ff4fc0d3f805a231b40e868e628dec75"
  locator := "US:6057/f/1"
  words := "The Secretary, after consultation with the Commissioner of Social Security, may prescribe such regulations as may be necessary to carry out the provisions of this section."
  message := "Review plan filings"
  sample := "credits-us-6057"
  replay := 13281
  basis := "养老金计划规章须先咨询社保专员。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6057&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.consultation_required"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.prescribe .planRecords) (⟨true,true⟩)

def «US:6103#536.0» : Site where
  address := ⟨"US:6103", 536, 0⟩
  digest := "43bc6b8270fd12d83cab2d327ce25489ad0b0b1998265c7ff2b62576abce2f5c"
  locator := "US:6103/q"
  words := "The Secretary is authorized to prescribe such other regulations as are necessary to carry out the provisions of this section."
  message := "Regulatory restrictions"
  sample := "credits-us-6103"
  replay := 13317
  basis := "必要的保密规章属于授权事项。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6103&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.consultation_required"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.prescribe .returnConfidentiality) (⟨true,true⟩)

def «US:6105#16.0» : Site where
  address := ⟨"US:6105", 16, 0⟩
  digest := "349b5f4914267078edf80e041ec2b4a958216f7c161e3d9687371e1bd6f1afb4"
  locator := "US:6105/d"
  words := "For penalties for the unauthorized disclosure of tax convention information which is return or return information, see sections 7213, 7213A, and 7431."
  message := "Sections 7213 and 7431"
  sample := "credits-us-6105"
  replay := 13308
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6105&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7213", "US:7213A", "US:7431"]

def «US:6110#99.0» : Site where
  address := ⟨"US:6110", 99, 0⟩
  digest := "1e734bd4fea09746080090c2943d886b7bf17ce61d93554deef51f121ac72be8"
  locator := "US:6110/m"
  words := "Except as otherwise provided in this title, or with respect to a discovery order made in connection with a judicial proceeding, the Secretary shall not be required by any Court to make any written determination or background file document open or available to public inspection, or to refrain from disclosure of any such documents."
  message := "Exclusive disclosure rules subject to Title 26 and discovery orders"
  sample := "credits-us-6110"
  replay := 13316
  basis := "审查法院要求公开或禁止公开书面决定的限制、税法特别规定与诉讼取证令例外。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6110&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.discovery_saves"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.disclosure) (⟨true,true,false,true⟩)

def «US:6159#24.0» : Site where
  address := ⟨"US:6159", 24, 0⟩
  digest := "e5cb8f73eccc23ea528c37a79dd88cdcf6f7acd42ddd646924950904aac385aa"
  locator := "US:6159/e"
  words := "The Secretary shall establish procedures for an independent administrative review of terminations of installment agreements under this section for taxpayers who request such a review."
  message := "Independent administrative review"
  sample := "credits-us-6159"
  replay := 13320
  basis := "区分设立程序的义务与协议终止后应申请独立复核的权利。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6159&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.review_on_request"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.termination) (⟨true,true⟩)

def «US:6161#9.0» : Site where
  address := ⟨"US:6161", 9, 0⟩
  digest := "401f2a70e1d1a7d52af9f89cb966e44c8b54fd54806ad45eddc30fb1f4d34b8b"
  locator := "US:6161/d/1"
  words := "For extension of the period of limitation in case of an extension under subsection (a)(2) or subsection (b)(2), see section 6503(d)."
  message := "6503"
  sample := "credits-us-6161"
  replay := 13321
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6161&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6503/d"]

def «US:6161#10.0» : Site where
  address := ⟨"US:6161", 10, 0⟩
  digest := "401f2a70e1d1a7d52af9f89cb966e44c8b54fd54806ad45eddc30fb1f4d34b8b"
  locator := "US:6161/d/2"
  words := "For authority of the Secretary to require security in case of an extension under subsection (a)(2) or subsection (b), see section 6165."
  message := "6165 security"
  sample := "credits-us-6161"
  replay := 13321
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6161&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6165"]

def «US:6161#11.0» : Site where
  address := ⟨"US:6161", 11, 0⟩
  digest := "401f2a70e1d1a7d52af9f89cb966e44c8b54fd54806ad45eddc30fb1f4d34b8b"
  locator := "US:6161/d/3"
  words := "For time for performing certain acts postponed by reason of war, see section 7508, and by reason of Presidentially declared disaster or terroristic or military action, see section 7508A."
  message := "7508"
  sample := "credits-us-6161"
  replay := 13321
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6161&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7508", "US:7508A"]

def «US:6163#2.0» : Site where
  address := ⟨"US:6163", 2, 0⟩
  digest := "d7ef1909e8a671a3d74f3fff5252a221846206e76560fc366763ac84328fd73f"
  locator := "US:6163/c"
  words := "For authority of the Secretary to require security in the case of an extension under this section, see section 6165."
  message := "6165"
  sample := "credits-us-6163"
  replay := 13322
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6163&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6165"]

def «US:6166#114.0» : Site where
  address := ⟨"US:6166", 114, 0⟩
  digest := "c5e69e23dde388b885911d159222227cb57d1694f8454de777c87e500a6abac3"
  locator := "US:6166/j"
  words := "The Secretary shall prescribe such regulations as may be necessary to the application of this section."
  message := "Regulations"
  sample := "credits-us-6166"
  replay := 13325
  basis := "遗产税分期所需规章属于法定义务。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6166&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.consultation_required"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.prescribe .estateInstallments) (⟨true,true⟩)

def «US:6166#115.0» : Site where
  address := ⟨"US:6166", 115, 0⟩
  digest := "c5e69e23dde388b885911d159222227cb57d1694f8454de777c87e500a6abac3"
  locator := "US:6166/k/1"
  words := "For authority of the Secretary to require security in the case of an extension under this section, see section 6165."
  message := "6165"
  sample := "credits-us-6166"
  replay := 13325
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6166&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6165"]

def «US:6166#116.0» : Site where
  address := ⟨"US:6166", 116, 0⟩
  digest := "c5e69e23dde388b885911d159222227cb57d1694f8454de777c87e500a6abac3"
  locator := "US:6166/k/2"
  words := "For special lien (in lieu of bond) in the case of an extension under this section, see section 6324A."
  message := "6324A"
  sample := "credits-us-6166"
  replay := 13325
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6166&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6324A"]

def «US:6166#117.0» : Site where
  address := ⟨"US:6166", 117, 0⟩
  digest := "c5e69e23dde388b885911d159222227cb57d1694f8454de777c87e500a6abac3"
  locator := "US:6166/k/3"
  words := "For extension of the period of limitation in the case of an extension under this section, see section 6503(d)."
  message := "6503"
  sample := "credits-us-6166"
  replay := 13325
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6166&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6503/d"]

def «US:6167#16.0» : Site where
  address := ⟨"US:6167", 16, 0⟩
  digest := "32c4ce371cbde77c6a0f4693be3767e4c072f26308cd6b4bdc5e0aec9e97afb3"
  locator := "US:6167/e"
  words := "If the time for payment for any amount of tax has been extended under this section, interest payable under section 6601 on any unpaid portion of such amount shall be paid annually at the same time as, and as part of, each installment payment of the tax. Interest, on that part of a deficiency prorated under this section to any installment the date for payment of which has not arrived, for the period before the date fixed for the last installment preceding the assessment of the deficiency, shall be paid upon notice and demand from the Secretary."
  message := "Annual 6601 interest"
  sample := "credits-us-6167"
  replay := 13324
  basis := "分别输入按 §6601 算好的年度利息和截止日前的补税利息，检验到期方式及 §6167(d) 的过错例外。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6167&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6601&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.deficiency_exception"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.interest) (⟨true,500,true,false,true,160⟩)

def «US:6167#21.0» : Site where
  address := ⟨"US:6167", 21, 0⟩
  digest := "32c4ce371cbde77c6a0f4693be3767e4c072f26308cd6b4bdc5e0aec9e97afb3"
  locator := "US:6167/h/1"
  words := "For authority of the Secretary to require security in the case of an extension under this section, see section 6165."
  message := "6165"
  sample := "credits-us-6167"
  replay := 13324
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6167&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6165"]

def «US:6167#22.0» : Site where
  address := ⟨"US:6167", 22, 0⟩
  digest := "32c4ce371cbde77c6a0f4693be3767e4c072f26308cd6b4bdc5e0aec9e97afb3"
  locator := "US:6167/h/2"
  words := "For extension of the period of limitation in the case of an extension under this section, see section 6503(e)."
  message := "6503"
  sample := "credits-us-6167"
  replay := 13324
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6167&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6503/e"]

def «US:617#24.0» : Site where
  address := ⟨"US:617", 24, 0⟩
  digest := "1564aaa28b3148dc4fd3d8ca606b018bd90ced73d9eb9f1797964c778fd1092e"
  locator := "US:617/e/2"
  words := "The Secretary shall prescribe such regulations as he may deem necessary to provide for adjustments to the basis of property to reflect gain recognized under subsection (d)(1)."
  message := "Review regulatory basis adjustments"
  sample := "credits-us-617"
  replay := 13553
  basis := "部长认为必要时须制定反映勘探支出转回收益的税基规章。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section617&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.consultation_required"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.prescribe .miningBasis) (⟨true,true⟩)

def «US:6207#0.0» : Site where
  address := ⟨"US:6207", 0, 0⟩
  digest := "09c47f34d8bc732d656db956de59f6ae253828945a75da97e71eec45040cc05a"
  locator := "US:6207/1"
  words := "For prohibition of suits to restrain assessment of any tax, see section 7421."
  message := "7421"
  sample := "credits-us-6207"
  replay := 13336
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6207&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7421"]

def «US:6214#4.0» : Site where
  address := ⟨"US:6214", 4, 0⟩
  digest := "50f7328ab43df4aaf1fe0deb9f509170218514aa9dde2df4da0d9fc7b8f8c794"
  locator := "US:6214/e"
  words := "For provision giving Tax Court jurisdiction to order a refund of an overpayment and to award sanctions, see section 6512(b)(2)."
  message := "6512(b)"
  sample := "credits-us-6214"
  replay := 13339
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6214&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6512/b/2"]

def «US:6215#2.0» : Site where
  address := ⟨"US:6215", 2, 0⟩
  digest := "58f53693d92e5d0ca2d2a46602444ea66404ff41e5009a50ec9ecee52366626e"
  locator := "US:6215/b/2"
  words := "For dismissal of petition by Tax Court as affirmation of deficiency as determined by the Secretary, see section 7459(d)."
  message := "Tax Court proceedings"
  sample := "credits-us-6215"
  replay := 13340
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6215&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7459/d"]

def «US:6215#3.0» : Site where
  address := ⟨"US:6215", 3, 0⟩
  digest := "58f53693d92e5d0ca2d2a46602444ea66404ff41e5009a50ec9ecee52366626e"
  locator := "US:6215/b/3"
  words := "For decision of Tax Court that tax is barred by limitation as its decision that there is no deficiency, see section 7459(e)."
  message := "Tax Court proceedings"
  sample := "credits-us-6215"
  replay := 13340
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6215&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7459/e"]

def «US:6215#4.0» : Site where
  address := ⟨"US:6215", 4, 0⟩
  digest := "58f53693d92e5d0ca2d2a46602444ea66404ff41e5009a50ec9ecee52366626e"
  locator := "US:6215/b/4"
  words := "For assessment of damages awarded by Tax Court for instituting proceedings merely for delay, see section 6673."
  message := "Tax Court proceedings"
  sample := "credits-us-6215"
  replay := 13340
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6215&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6673"]

def «US:6215#5.0» : Site where
  address := ⟨"US:6215", 5, 0⟩
  digest := "58f53693d92e5d0ca2d2a46602444ea66404ff41e5009a50ec9ecee52366626e"
  locator := "US:6215/b/5"
  words := "For rules applicable to Tax Court proceedings, see generally subchapter C of chapter 76."
  message := "Tax Court proceedings"
  sample := "credits-us-6215"
  replay := 13340
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6215&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7441", "US:7442", "US:7443", "US:7443A", "US:7444", "US:7445", "US:7446", "US:7447", "US:7447A", "US:7448", "US:7451", "US:7452", "US:7453", "US:7454", "US:7455", "US:7456", "US:7457", "US:7458", "US:7459", "US:7460", "US:7461", "US:7462", "US:7463", "US:7464", "US:7465", "US:7466", "US:7470", "US:7470A", "US:7471", "US:7472", "US:7473", "US:7474", "US:7475", "US:7476", "US:7477", "US:7478", "US:7479"]

def «US:6215#6.0» : Site where
  address := ⟨"US:6215", 6, 0⟩
  digest := "58f53693d92e5d0ca2d2a46602444ea66404ff41e5009a50ec9ecee52366626e"
  locator := "US:6215/b/6"
  words := "For extension of time for paying amount determined as deficiency, see section 6161(b)."
  message := "6161"
  sample := "credits-us-6215"
  replay := 13340
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6215&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6161/b"]

def «US:6216#0.0» : Site where
  address := ⟨"US:6216", 0, 0⟩
  digest := "ae2a7fff0f291647f4707293a2414e8729433bc5bf14b2865d06f6bcb18de95e"
  locator := "US:6216/1"
  words := "For procedures relating to receivership proceedings, see subchapter B of chapter 70."
  message := "subchapter B of chapter 70"
  sample := "credits-us-6216"
  replay := 13341
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6216&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6871", "US:6872", "US:6873"]

def «US:6304#10.0» : Site where
  address := ⟨"US:6304", 10, 0⟩
  digest := "37f3120526cb6575f0bac5796f870db372c7746547846371dcbe3ae799a2a927"
  locator := "US:6304/c"
  words := "For civil action for violations of this section, see section 7433."
  message := "7433"
  sample := "credits-us-6304"
  replay := 13328
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6304&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7433"]

def «US:6305#6.0» : Site where
  address := ⟨"US:6305", 6, 0⟩
  digest := "a1a0465883dece205b50dd1b87676e39fc2e74b7eedf76ee62c5b181e5db4b14"
  locator := "US:6305/b"
  words := "No court of the United States, whether established under article I or article III of the Constitution, shall have jurisdiction of any action, whether legal or equitable, brought to restrain or review the assessment and collection of amounts by the Secretary under subsection (a), nor shall any such assessment and collection be subject to review by the Secretary in any proceeding. This subsection does not preclude any legal, equitable, or administrative action against the State by an individual in any State court or before any State agency to determine his liability for any amount assessed against him and collected, or to recover any such amount collected from him, under this section."
  message := "State forum"
  sample := "credits-us-6305"
  replay := 13329
  basis := "第一项表示属于法定征收或抵减，第二项指定救济途径，检验本款的禁止和保留范围。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6305&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.review_forums"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.forum true) ((true, .individualAgainstStateInStateForum))

def «US:6306#51.0» : Site where
  address := ⟨"US:6306", 51, 0⟩
  digest := "a7a9692a87550eeddd247a082c99d27ecc76747ee8964a718c29ee26826e8f49"
  locator := "US:6306/k/1"
  words := "For damages for certain unauthorized collection actions by persons performing services under a qualified tax collection contract, see section 7433A."
  message := "7433A"
  sample := "credits-us-6306"
  replay := 13330
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6306&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7433A"]

def «US:6306#52.0» : Site where
  address := ⟨"US:6306", 52, 0⟩
  digest := "a7a9692a87550eeddd247a082c99d27ecc76747ee8964a718c29ee26826e8f49"
  locator := "US:6306/k/2"
  words := "For application of Taxpayer Assistance Orders to persons performing services under a qualified tax collection contract, see section 7811(g)."
  message := "7811"
  sample := "credits-us-6306"
  replay := 13330
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6306&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7811/g"]

def «US:6307#7.0» : Site where
  address := ⟨"US:6307", 7, 0⟩
  digest := "6315681059b0cdc3adc9d81b7c20d80c4eb19d069130cfb57917bcdf061abc67"
  locator := "US:6307/c/2"
  words := "For the current fiscal year, all actual and estimated funds received or to be received in the account, all actual and estimated administrative and program costs, the number of all actual and estimated special compliance personnel hired and employed under the program, and the actual and estimated revenue actually collected or to be collected by such personnel."
  message := "Current and following year estimates"
  sample := "credits-us-6307"
  replay := 13331
  basis := "按三月份期限核对四个委员会、上一年实绩、当年实绩与预计数、下一年预计数。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6307&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.current_and_next_estimates"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.report) (TaxLaw.CollectionEvidence.annual)

def «US:6307#8.0» : Site where
  address := ⟨"US:6307", 8, 0⟩
  digest := "6315681059b0cdc3adc9d81b7c20d80c4eb19d069130cfb57917bcdf061abc67"
  locator := "US:6307/c/3"
  words := "For the following fiscal year, an estimate of all funds to be received in the account, all estimated administrative and program costs, the estimated number of special compliance personnel hired and employed under the program, and the estimated revenue to be collected by such personnel."
  message := "Current and following year estimates"
  sample := "credits-us-6307"
  replay := 13331
  basis := "按三月份期限核对四个委员会、上一年实绩、当年实绩与预计数、下一年预计数。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6307&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.current_and_next_estimates"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.report) (TaxLaw.CollectionEvidence.annual)

def «US:6314#2.0» : Site where
  address := ⟨"US:6314", 2, 0⟩
  digest := "e8386c96b798eca65778c2e52adf03be08b8080cd7d99e94965713253f3b535a"
  locator := "US:6314/c/1"
  words := "For receipt required to be furnished by employer to employee with respect to employment taxes, see section 6051."
  message := "6051"
  sample := "credits-us-6314"
  replay := 13333
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6314&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6051"]

def «US:6314#3.0» : Site where
  address := ⟨"US:6314", 3, 0⟩
  digest := "e8386c96b798eca65778c2e52adf03be08b8080cd7d99e94965713253f3b535a"
  locator := "US:6314/c/2"
  words := "For receipt of discharge of fiduciary from personal liability, see section 2204."
  message := "2204"
  sample := "credits-us-6314"
  replay := 13333
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6314&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:2204"]

def «US:6320#15.0» : Site where
  address := ⟨"US:6320", 15, 0⟩
  digest := "d606dea7cdce699a0bb791d8b662abeac622f3aa64d3d0e343abc9449f9935d8"
  locator := "US:6320/b/4"
  words := "To the extent practicable, a hearing under this section shall be held in conjunction with a hearing under section 6330."
  message := "Coordinate 6330 hearing"
  sample := "credits-us-6320"
  replay := 13342
  basis := "同时有留置权和扣押听证且可行时一并举行。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6320&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6330&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.impracticable"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.jointHearing) ((true, true))

def «US:6327#0.0» : Site where
  address := ⟨"US:6327", 0, 0⟩
  digest := "14301dbeb4fd8306b862f2feb8cb75741a66dd25b95fa060122bf4c49fd49547"
  locator := "US:6327/1"
  words := "For lien in case of tax on distilled spirits, see section 5004."
  message := "5004"
  sample := "credits-us-6327"
  replay := 13350
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6327&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5004"]

def «US:6330#25.0» : Site where
  address := ⟨"US:6330", 25, 0⟩
  digest := "9b1767630d6a3dce58e57c186b5782091a051a01d71abf76acd7d3447b90b513"
  locator := "US:6330/c/3"
  words := "The determination by an appeals officer under this subsection shall take into consideration—"
  message := "Verification, issues raised and balance"
  sample := "credits-us-6330"
  replay := 13343
  basis := "逐项判断听证争点是否允许提出，再核验法定程序、可受理争点与征收侵扰程度。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6330&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6330-1.pdf"]
  lemma := "TaxLaw.CollectionEvidence.issue_and_opportunity"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.determination) (⟨true,true,[TaxLaw.CollectionEvidence.alternative],true⟩)

def «US:6330#26.0» : Site where
  address := ⟨"US:6330", 26, 0⟩
  digest := "9b1767630d6a3dce58e57c186b5782091a051a01d71abf76acd7d3447b90b513"
  locator := "US:6330/c/3/A"
  words := "the verification presented under paragraph (1);"
  message := "Verification, issues raised and balance"
  sample := "credits-us-6330"
  replay := 13343
  basis := "逐项判断听证争点是否允许提出，再核验法定程序、可受理争点与征收侵扰程度。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6330&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6330-1.pdf"]
  lemma := "TaxLaw.CollectionEvidence.issue_and_opportunity"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.determination) (⟨true,true,[TaxLaw.CollectionEvidence.alternative],true⟩)

def «US:6330#27.0» : Site where
  address := ⟨"US:6330", 27, 0⟩
  digest := "9b1767630d6a3dce58e57c186b5782091a051a01d71abf76acd7d3447b90b513"
  locator := "US:6330/c/3/B"
  words := "the issues raised under paragraph (2); and"
  message := "Verification, issues raised and balance"
  sample := "credits-us-6330"
  replay := 13343
  basis := "逐项判断听证争点是否允许提出，再核验法定程序、可受理争点与征收侵扰程度。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6330&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6330-1.pdf"]
  lemma := "TaxLaw.CollectionEvidence.issue_and_opportunity"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.determination) (⟨true,true,[TaxLaw.CollectionEvidence.alternative],true⟩)

def «US:6330#28.0» : Site where
  address := ⟨"US:6330", 28, 0⟩
  digest := "9b1767630d6a3dce58e57c186b5782091a051a01d71abf76acd7d3447b90b513"
  locator := "US:6330/c/3/C"
  words := "whether any proposed collection action balances the need for the efficient collection of taxes with the legitimate concern of the person that any collection action be no more intrusive than necessary."
  message := "Verification, issues raised and balance"
  sample := "credits-us-6330"
  replay := 13343
  basis := "逐项判断听证争点是否允许提出，再核验法定程序、可受理争点与征收侵扰程度。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6330&num=0&edition=prelim", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6330-1.pdf"]
  lemma := "TaxLaw.CollectionEvidence.issue_and_opportunity"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.determination) (⟨true,true,[TaxLaw.CollectionEvidence.alternative],true⟩)

def «US:6331#67.0» : Site where
  address := ⟨"US:6331", 67, 0⟩
  digest := "394f9fad4f1f834ddc38a295cf6ac5088e3b292340e9048e6cdd5d548e37ac7c"
  locator := "US:6331/l/3"
  words := "For release and notice of release of levy, see section 6343."
  message := "6343"
  sample := "credits-us-6331"
  replay := 13344
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6331&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6343"]

def «US:6344#0.0» : Site where
  address := ⟨"US:6344", 0, 0⟩
  digest := "c959fdaf0c709da3dd09581b47f695d5c35b52d79a97b96f7e6904f5c7c1578e"
  locator := "US:6344/a"
  words := "For period within which levy may be begun in case of—"
  message := "For period within which levy may be begun in case of—"
  sample := "credits-us-6344"
  replay := 13362
  basis := "按税种区分 §6502(a) 与 §6503(a)(1) 的查阅指引。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6344&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.levy_destinations"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.levy) (.incomeEstateGiftOr41Through44)

def «US:6402#67.0» : Site where
  address := ⟨"US:6402", 67, 0⟩
  digest := "0e3bfe3a2bd3e31bd320ffca69d2249d7fd88b5f12cc76c9ef488ce7a87776da"
  locator := "US:6402/g"
  words := "No court of the United States shall have jurisdiction to hear any action, whether legal or equitable, brought to restrain or review a reduction authorized by subsection (c), (d), (e), or (f). No such reduction shall be subject to review by the Secretary in an administrative proceeding. No action brought against the United States to recover the amount of any such reduction shall be considered to be a suit for refund of tax. This subsection does not preclude any legal, equitable, or administrative action against the Federal agency or State to which the amount of such reduction was paid or any such action against the Commissioner of Social Security which is otherwise available with respect to recoveries of overpayments of benefits under section 204 of the Social Security Act."
  message := "Challenge underlying obligation with creditor"
  sample := "credits-us-6402"
  replay := 13369
  basis := "第一项表示属于法定征收或抵减，第二项指定救济途径，检验本款的禁止和保留范围。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6402&num=0&edition=prelim"]
  lemma := "TaxLaw.CollectionEvidence.review_forums"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.CollectionEvidence.forum false) ((true, .againstPayeeAgencyOrState))

def «US:6422#0.0» : Site where
  address := ⟨"US:6422", 0, 0⟩
  digest := "73837953fe3453be08540c0c92f2c495a2d2c60b244dfb212e3afa3585c50381"
  locator := "US:6422/1"
  words := "For limitations on credits and refunds, see subchapter B of chapter 66."
  message := "subchapter B of chapter 66"
  sample := "credits-us-6422"
  replay := 13367
  basis := "按 §7806(a) 核对本段的查阅指引。各目标条文另有适用条件。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6422&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section7806&num=0&edition=prelim"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6511", "US:6512", "US:6513", "US:6514", "US:6515"]

def «US:6501#10.0» : Site where
  address := ⟨"US:6501", 10, 0⟩
  digest := "276133ecc8872799cf56382d517684ab4df4ae924d3e94fd38cd0bfa633fe5cd"
  locator := "US:6501/c/5"
  words := "For special rules applicable in cases where the adjustment of certain taxes allowed as a credit against income taxes or estate taxes results in additional tax, see section 905(c) (relating to the foreign tax credit for income tax purposes) and section 2016 (relating to taxes of foreign countries, States, etc., claimed as credit against estate taxes)."
  message := "Agreement special rules"
  sample := "credits-us-6501"
  replay := 12655
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6501/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s905/", "https://uscode.house.gov/us/usc/119-142/t26/s2016/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:905/c", "US:2016"]

def «US:6501#66.0» : Site where
  address := ⟨"US:6501", 66, 0⟩
  digest := "276133ecc8872799cf56382d517684ab4df4ae924d3e94fd38cd0bfa633fe5cd"
  locator := "US:6501/p"
  words := "For period of limitations for assessment and collection in the case of a joint income return filed after separate returns have been filed, see section 6013(b)(3) and (4)."
  message := "6013(b)(3) and (4)"
  sample := "credits-us-6501"
  replay := 12655
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6501/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6013/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6013/b/3", "US:6013/b/4"]

def «US:6503#34.0» : Site where
  address := ⟨"US:6503", 34, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k"
  words := "For suspension in case of—"
  message := "Special suspensions"
  sample := "credits-us-6503"
  replay := 12657
  basis := "此段引出暂停时效的五项导航，随后的 see 引文按 IRC §7806(a) 处理。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s547/", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter70-subchapterB.html", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter71.html", "https://uscode.house.gov/us/usc/119-142/t26/s6694/", "https://uscode.house.gov/us/usc/119-142/t26/s860/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:547/f", "26 USC chapter 70 subchapter B", "26 USC chapter 71", "US:6694/c/3", "US:860/h"]

def «US:6503#35.0» : Site where
  address := ⟨"US:6503", 35, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k/1"
  words := "Deficiency dividends of a personal holding company, see section 547(f)."
  message := "547(f)"
  sample := "credits-us-6503"
  replay := 12657
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s547/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:547/f"]

def «US:6503#36.0» : Site where
  address := ⟨"US:6503", 36, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k/2"
  words := "Receiverships, see subchapter B of chapter 70."
  message := "subchapter B of chapter 70"
  sample := "credits-us-6503"
  replay := 12657
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter70-subchapterB.html"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC chapter 70 subchapter B"]

def «US:6503#37.0» : Site where
  address := ⟨"US:6503", 37, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k/3"
  words := "Claims against transferees and fiduciaries, see chapter 71."
  message := "chapter 71"
  sample := "credits-us-6503"
  replay := 12657
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter71.html"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC chapter 71"]

def «US:6503#38.0» : Site where
  address := ⟨"US:6503", 38, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k/4"
  words := "Tax return preparers, see section 6694(c)(3)."
  message := "6694(c)(3)"
  sample := "credits-us-6503"
  replay := 12657
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6694/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6694/c/3"]

def «US:6503#39.0» : Site where
  address := ⟨"US:6503", 39, 0⟩
  digest := "11abcf2a48b4d119fd67dc469eed263717e8be78d605d7ea85c80b32647a6f18"
  locator := "US:6503/k/5"
  words := "Deficiency dividends in the case of a regulated investment company or a real estate investment trust, see section 860(h)."
  message := "860(h)"
  sample := "credits-us-6503"
  replay := 12657
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6503/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s860/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:860/h"]

def «US:6504#1.0» : Site where
  address := ⟨"US:6504", 1, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/1"
  words := "Adjustments to accrued foreign taxes, see section 905(c)."
  message := "905(c)"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s905/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:905/c"]

def «US:6504#2.0» : Site where
  address := ⟨"US:6504", 2, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/2"
  words := "Change of treatment with respect to itemized deductions where taxpayer and his spouse make separate returns, see section 63(e)(3)."
  message := "63(e)(3)"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s63/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:63/e/3"]

def «US:6504#3.0» : Site where
  address := ⟨"US:6504", 3, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/3"
  words := "Involuntary conversion of property, see section 1033(a)(2)(C) and (D)."
  message := "1033(a)(2)(C) and (D)"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s1033/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:1033/a/2/C", "US:1033/a/2/D"]

def «US:6504#4.0» : Site where
  address := ⟨"US:6504", 4, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/4"
  words := "Application by fiduciary for discharge from personal liability for estate tax, see section 2204."
  message := "2204"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s2204/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:2204"]

def «US:6504#5.0» : Site where
  address := ⟨"US:6504", 5, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/5"
  words := "Insolvent banks and trust companies, see section 7507."
  message := "7507"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7507/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7507"]

def «US:6504#6.0» : Site where
  address := ⟨"US:6504", 6, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/6"
  words := "Service in a combat zone, etc., see section 7508."
  message := "7508"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7508/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7508"]

def «US:6504#7.0» : Site where
  address := ⟨"US:6504", 7, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/7"
  words := "Claims against transferees and fiduciaries, see chapter 71."
  message := "chapter 71"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/t26/subtitleF-chapter71.html"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC chapter 71"]

def «US:6504#8.0» : Site where
  address := ⟨"US:6504", 8, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/8"
  words := "Assessments to recover excessive amounts paid under section 6420 (relating to gasoline used on farms), 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), or 6427 (relating to fuels not used for taxable purposes) and assessments of civil penalties under section 6675 for excessive claims under section 6420, 6421, or 6427, see section 6206."
  message := "6206"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6206/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6206"]

def «US:6504#9.0» : Site where
  address := ⟨"US:6504", 9, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/9"
  words := "Assessment and collection of interest, see section 6601(g)."
  message := "6601(g)"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6601/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6601/g"]

def «US:6504#10.0» : Site where
  address := ⟨"US:6504", 10, 0⟩
  digest := "4475031cf005c3b1cfd8ad076f630e3e60f1a751415291b2e9146d2e2a4881b9"
  locator := "US:6504/10"
  words := "Assessment of civil penalties under section 6694 or 6695, see section 6696(d)(1)."
  message := "6696(d)(1)"
  sample := "credits-us-6504"
  replay := 12658
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6504/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6696/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6696/d/1"]

def «US:6511#43.0» : Site where
  address := ⟨"US:6511", 43, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/1"
  words := "For time return deemed filed and tax considered paid, see section 6513."
  message := "6513"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6513"]

def «US:6511#44.0» : Site where
  address := ⟨"US:6511", 44, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/2"
  words := "For limitations with respect to certain credits against estate tax, see sections 2014(b) and 2015."
  message := "2014(b) and 2015"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s2014/", "https://uscode.house.gov/us/usc/119-142/t26/s2015/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:2014/b", "US:2015"]

def «US:6511#45.0» : Site where
  address := ⟨"US:6511", 45, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/3"
  words := "For limitations in case of floor stocks refunds, see section 6412."
  message := "6412"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6412/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6412"]

def «US:6511#46.0» : Site where
  address := ⟨"US:6511", 46, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/4"
  words := "For a period of limitations for credit or refund in the case of joint income returns after separate returns have been filed, see section 6013(b)(3)."
  message := "6013(b)(3)"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6013/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6013/b/3"]

def «US:6511#47.0» : Site where
  address := ⟨"US:6511", 47, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/5"
  words := "For limitations in case of payments under section 6420 (relating to gasoline used on farms), see section 6420(b)."
  message := "6420(b)"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6420/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6420/b"]

def «US:6511#48.0» : Site where
  address := ⟨"US:6511", 48, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/6"
  words := "For limitations in case of payments under section 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), see section 6421(d)."
  message := "6421(d)"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6421/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6421/d"]

def «US:6511#49.0» : Site where
  address := ⟨"US:6511", 49, 0⟩
  digest := "96f1333f1d3b40ceeedb10cbeebf6fd80d806403d4f4ac2b462de03d4d8500d7"
  locator := "US:6511/i/7"
  words := "For a period of limitations for refund of an overpayment of penalties imposed under section 6694 or 6695, see section 6696(d)(2)."
  message := "6696(d)(2)"
  sample := "credits-us-6511"
  replay := 12659
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6511/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6696/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6696/d/2"]

def «US:6512#18.0» : Site where
  address := ⟨"US:6512", 18, 0⟩
  digest := "738f6ffe208da3488043da1df6a9308543ac5973f2cffa0ae9bed96a40ce0209"
  locator := "US:6512/c/1"
  words := "For provisions allowing determination of tax in title 11 cases, see section 505(a) of title 11 of the United States Code."
  message := "505(a) of title 11 of the United States Code"
  sample := "credits-us-6512"
  replay := 12660
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6512/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t11/s505/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["11 USC 505(a)"]

def «US:6512#19.0» : Site where
  address := ⟨"US:6512", 19, 0⟩
  digest := "738f6ffe208da3488043da1df6a9308543ac5973f2cffa0ae9bed96a40ce0209"
  locator := "US:6512/c/2"
  words := "For provision giving the Tax Court jurisdiction to award reasonable litigation costs in proceedings to enforce an overpayment determined by such court, see section 7430."
  message := "7430"
  sample := "credits-us-6512"
  replay := 12660
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6512/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7430/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7430"]

def «US:6515#1.0» : Site where
  address := ⟨"US:6515", 1, 0⟩
  digest := "34e4b261c4020bcc8d333f87c3358716eb45fcaee80d88794fef310ccee4ebce"
  locator := "US:6515/1"
  words := "Deficiency dividends of a personal holding company, see section 547."
  message := "547"
  sample := "credits-us-6515"
  replay := 12662
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6515/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s547/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:547"]

def «US:6515#2.0» : Site where
  address := ⟨"US:6515", 2, 0⟩
  digest := "34e4b261c4020bcc8d333f87c3358716eb45fcaee80d88794fef310ccee4ebce"
  locator := "US:6515/2"
  words := "Tentative carry-back adjustments, see section 6411."
  message := "6411"
  sample := "credits-us-6515"
  replay := 12662
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6515/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6411/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6411"]

def «US:6515#3.0» : Site where
  address := ⟨"US:6515", 3, 0⟩
  digest := "34e4b261c4020bcc8d333f87c3358716eb45fcaee80d88794fef310ccee4ebce"
  locator := "US:6515/3"
  words := "Service in a combat zone, etc., see section 7508."
  message := "7508"
  sample := "credits-us-6515"
  replay := 12662
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6515/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7508/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7508"]

def «US:6515#4.0» : Site where
  address := ⟨"US:6515", 4, 0⟩
  digest := "34e4b261c4020bcc8d333f87c3358716eb45fcaee80d88794fef310ccee4ebce"
  locator := "US:6515/4"
  words := "Suits for refund by taxpayers, see section 6532(a)."
  message := "6532(a)"
  sample := "credits-us-6515"
  replay := 12662
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6515/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6532/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6532/a"]

def «US:6515#5.0» : Site where
  address := ⟨"US:6515", 5, 0⟩
  digest := "34e4b261c4020bcc8d333f87c3358716eb45fcaee80d88794fef310ccee4ebce"
  locator := "US:6515/5"
  words := "Deficiency dividends of a regulated investment company or real estate investment trust, see section 860."
  message := "860"
  sample := "credits-us-6515"
  replay := 12662
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6515/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s860/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:860"]

def «US:6521#5.0» : Site where
  address := ⟨"US:6521", 5, 0⟩
  digest := "14e43f7b9a581ab9461c8c15b08b19012b649f9cf646d6b00a687ad784e53d65"
  locator := "US:6521/b"
  words := "For purposes of subsection (a), the terms “self-employment income” and “wages” shall have the same meaning as when used in section 1402(b)."
  message := "§§1402(b), 3121(a)"
  sample := "credits-us-6521"
  replay := 12784
  basis := "复用 §1402 年度自雇算法。普通社保工资以外另列协定覆盖的外国关联公司和铁路报酬。计算两种自雇税基，包含教会员工独立门槛、属地居民、协定和 2025、2026 社保上限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6521", "https://www.govinfo.gov/link/uscode/26/1401", "https://www.govinfo.gov/link/uscode/26/1402", "https://www.govinfo.gov/link/uscode/26/3121", "https://www.govinfo.gov/link/uscode/26/3201", "https://www.govinfo.gov/link/uscode/26/3211", "https://www.ssa.gov/oact/cola/cbb.html"]
  lemma := "TaxLaw.ReviewFederal.covered_pay_uses_remaining_base"
  rule := TaxLaw.ReviewFederal.correctionBases

def «US:6531#9.1» : Site where
  address := ⟨"US:6531", 9, 1⟩
  digest := "42b74ea5cc7465270401cbd07f2419cca1f0cfd82bbffa0dc961bb5291b6841d"
  locator := "US:6531"
  words := "The time during which the person committing any of the various offenses arising under the internal revenue laws is outside the United States or is a fugitive from justice within the meaning of section 3290 of Title 18 of the United States Code, shall not be taken as any part of the time limited by law for the commencement of such proceedings. (The preceding sentence shall also be deemed an amendment to section 3748(a) of the Internal Revenue Code of 1939, and shall apply in lieu of the sentence in section 3748(a) which relates to the time during which a person committing an offense is absent from the district wherein the same is committed, except that such amendment shall apply only if the period of limitations under section 3748 would, without the application of such amendment, expire more than 3 years after the date of enactment of this title, and except that such period shall not, with the application of this amendment, expire prior to the date which is 3 years after the date of enactment of this title.) Where a complaint is instituted before a commissioner of the United States within the period above limited, the time shall be extended until the date which is 9 months after the date of the making of the complaint before the commissioner of the United States. For the purpose of determining the periods of limitation on criminal prosecutions, the rules of section 6513 shall be applicable."
  message := "§6513 date; excluded days and timely complaint"
  sample := "credits-us-6531"
  replay := 12785
  basis := "先按完成犯罪的事件和 §6513 决定起算日。提前报税视为到期日报税，逾期用实际日，工资税、预扣、预缴及其他独立行为分别处理。再复用三年或六年、离境或逃避司法中止和及时控告九个月的算法。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6531", "https://www.govinfo.gov/link/uscode/26/6513", "https://www.govinfo.gov/link/uscode/18/3290", "https://www.govinfo.gov/content/pkg/USREPORTS-390/pdf/USREPORTS-390-222.pdf"]
  lemma := "TaxLaw.ReviewFederal.filing_date_controls_early_and_late"
  rule := TaxLaw.ReviewFederal.prosecutionClock

def «US:6533#0.0» : Site where
  address := ⟨"US:6533", 0, 0⟩
  digest := "f4c12ad6a37e316773dc4987ae18d71442dba3369a2e0bfeded248c2d08b7214"
  locator := "US:6533/1"
  words := "For period of limitation in respect of civil actions for fines, penalties, and forfeitures, see section 2462 of Title 28 of the United States Code."
  message := "2462 of Title 28 of the United States Code"
  sample := "credits-us-6533"
  replay := 12786
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 2462 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6533", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/2462"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 2462"]

def «US:6533#1.0» : Site where
  address := ⟨"US:6533", 1, 0⟩
  digest := "f4c12ad6a37e316773dc4987ae18d71442dba3369a2e0bfeded248c2d08b7214"
  locator := "US:6533/2"
  words := "For extensions of time by reason of armed service in a combat zone, see section 7508."
  message := "7508"
  sample := "credits-us-6533"
  replay := 12786
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7508 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6533", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7508"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7508"]

def «US:6533#2.0» : Site where
  address := ⟨"US:6533", 2, 0⟩
  digest := "f4c12ad6a37e316773dc4987ae18d71442dba3369a2e0bfeded248c2d08b7214"
  locator := "US:6533/3"
  words := "For suspension of running of statute until 3 years after termination of hostilities, see section 3287 of Title 18 ."
  message := "3287 of Title 18 "
  sample := "credits-us-6533"
  replay := 12786
  basis := "§6533(3) 的 see 引文保留了三年的历史表述。按 §7806(a) 跳转 18 USC §3287，该条现行终止敌对行动后的期间是五年，并有特定适用条件。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6533", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/18/3287"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["18 USC 3287"]

def «US:66#14.4» : Site where
  address := ⟨"US:66", 14, 4⟩
  digest := "4e70fbb1183c7f7aae311948d89e0bee07c6fa9b3544ed0ec58bd735da9c1937"
  locator := "US:66/c"
  words := "then, for purposes of this title, such item of community income shall be included in the gross income of the other spouse (and not in the gross income of the individual). Under procedures prescribed by the Secretary, if, taking into account all the facts and circumstances, it is inequitable to hold the individual liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under the preceding sentence, the Secretary may relieve such individual of such liability."
  message := "Check agency determination and amount against liability"
  sample := "income-us-66"
  replay := 11279
  basis := "先判强制所得转移，再按 Rev. Proc. 2013-34 核验公平救济门槛、可归属份额、资产转让例外及 IRS 的实际决定。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section66&num=0&edition=prelim", "https://www.irs.gov/pub/irs-drop/rp-13-34.pdf"]
  lemma := "TaxLaw.HistoricalCreditEvidence.partial_and_pending"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.HistoricalCreditEvidence.equitable) (TaxLaw.HistoricalCreditEvidence.spouse)

def «US:6601#36.0» : Site where
  address := ⟨"US:6601", 36, 0⟩
  digest := "fc3db3fcb312e00d17ed71f25d93b03d1c6111a4db128776d844603dd4fe5ac9"
  locator := "US:6601/k"
  words := "For provisions prohibiting interest on certain adjustments in tax, see section 6205(a)."
  message := "§6205(a)"
  sample := "credits-us-6601"
  replay := 12649
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6601/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6205/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6205/a"]

def «US:6611#6.0» : Site where
  address := ⟨"US:6611", 6, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/d"
  words := "The provisions of section 6513 (except the provisions of subsection (c) thereof, applicable in determining the date of payment of tax for purposes of determining the period of limitation on credit or refund, shall be applicable in determining the date of payment for purposes of subsection (a)."
  message := "§6513 except (c)"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.employer_and_recipient_dates"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#30.0» : Site where
  address := ⟨"US:6611", 30, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/1"
  words := "For purposes of subsections (b)(3) and (e), a return shall not be treated as filed until it is filed in processible form."
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.refund_lag_and_late_filing"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#31.0» : Site where
  address := ⟨"US:6611", 31, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/2"
  words := "For purposes of paragraph (1), a return is in a processible form if—"
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.attachments_and_interest"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#32.0» : Site where
  address := ⟨"US:6611", 32, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/2/A"
  words := "such return is filed on a permitted form, and"
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.attachments_and_interest"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#33.0» : Site where
  address := ⟨"US:6611", 33, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/2/B"
  words := "such return contains—"
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.attachments_and_interest"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#34.0» : Site where
  address := ⟨"US:6611", 34, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/2/B/i"
  words := "the taxpayer’s name, address, and identifying number and the required signature, and"
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.absent_signature_fails"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#35.0» : Site where
  address := ⟨"US:6611", 35, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/g/2/B/ii"
  words := "sufficient required information (whether on the return or on required attachments) to permit the mathematical verification of tax liability shown on the return."
  message := "Processible return date, permitted form, identity, signature and sufficient information"
  sample := "credits-us-6611"
  replay := 12650
  basis := "§6611(d) 保留 §6513(a)、(b)、(d)、(e)，排除 (c)。按每次收件时的完整资料检查表格、身份、签名和计算所需项目，取首次可处理日，联算 §6611(b)、(e) 的逾期、45/180 日及公司分层利息。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s6513/", "https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://www.irs.gov/irm/part20/irm_20-002-004r"]
  lemma := "TaxLaw.ReviewCorporate.attachments_and_interest"
  rule := TaxLaw.ReviewCorporate.datedOverpayment

def «US:6611#36.0» : Site where
  address := ⟨"US:6611", 36, 0⟩
  digest := "ffe3a20d1699eb5b0f99e0d44ca60746cc012ed33f670d58ba28a7f3829a2058"
  locator := "US:6611/h"
  words := "For prohibition of administrative review, see section 6406."
  message := "§6406"
  sample := "credits-us-6611"
  replay := 12650
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6611/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6406/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6406"]

def «US:6612#0.0» : Site where
  address := ⟨"US:6612", 0, 0⟩
  digest := "8da592b12504a312777a0cf589137dbbbef3af243493ee705817bbe6aae67dfb"
  locator := "US:6612/a"
  words := "For interest on judgments for overpayments, see 28 U.S.C. 2411(a) ."
  message := "28 U.S.C. 2411(a) "
  sample := "credits-us-6612"
  replay := 12651
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6612/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t28/s2411/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 2411(a)"]

def «US:6612#1.0» : Site where
  address := ⟨"US:6612", 1, 0⟩
  digest := "8da592b12504a312777a0cf589137dbbbef3af243493ee705817bbe6aae67dfb"
  locator := "US:6612/b"
  words := "For provisions prohibiting interest on certain adjustments in tax, see section 6413(a)."
  message := "6413(a)"
  sample := "credits-us-6612"
  replay := 12651
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6612/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s6413/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6413/a"]

def «US:6612#2.0» : Site where
  address := ⟨"US:6612", 2, 0⟩
  digest := "8da592b12504a312777a0cf589137dbbbef3af243493ee705817bbe6aae67dfb"
  locator := "US:6612/c"
  words := "For other restrictions on interest, see sections 2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)."
  message := "2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)"
  sample := "credits-us-6612"
  replay := 12651
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6612/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s2014/", "https://uscode.house.gov/us/usc/119-142/t26/s6412/", "https://uscode.house.gov/us/usc/119-142/t26/s6413/", "https://uscode.house.gov/us/usc/119-142/t26/s6416/", "https://uscode.house.gov/us/usc/119-142/t26/s6419/", "https://uscode.house.gov/us/usc/119-142/t26/s6420/", "https://uscode.house.gov/us/usc/119-142/t26/s6421/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:2014/e", "US:6412", "US:6413/d", "US:6416", "US:6419", "US:6420", "US:6421"]

def «US:6621#11.0» : Site where
  address := ⟨"US:6621", 11, 0⟩
  digest := "236c599335701497945377f61ce6f4d555eeb8596165193a035537536aa0f93c"
  locator := "US:6621/b/3"
  words := "The Federal short-term rate for any month shall be the Federal short-term rate determined during such month by the Secretary in accordance with section 1274(d). Any such rate shall be rounded to the nearest full percent (or, if a multiple of ½ of 1 percent, such rate shall be increased to the next highest full percent)."
  message := "Rounded §1274(d) federal short-term rate"
  sample := "credits-us-6621"
  replay := 12652
  basis := "按日复利口径向最近整百分点取整，恰半向上。按季选定月并处理 §6654 的跨季 15 日。2025–26 采用 IRS 公布的季利率，可同时比较原始日复利利率。2026 年第二季以日复利得 3%，月复利 AFR 表的 3.50% 属于另一种口径。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6621/", "https://uscode.house.gov/us/usc/119-142/t26/s1274/", "https://uscode.house.gov/us/usc/119-142/t26/s6654/", "https://www.irs.gov/irb/2026-08_IRB", "https://www.irs.gov/irb/2026-06_IRB"]
  lemma := "TaxLaw.ReviewCorporate.half_rounds_up"
  rule := TaxLaw.ReviewCorporate.statutoryRate

def «US:6652#50.0» : Site where
  address := ⟨"US:6652", 50, 0⟩
  digest := "babdc58b78bfc3282c3d3691af38c56dc0fd5145cde14099a9c303932ce2fd59"
  locator := "US:6652/m"
  words := "For penalties for failure to file certain information returns with respect to alcohol and tobacco taxes, see, generally, subtitle E."
  message := "Subtitle E"
  sample := "credits-us-6652"
  replay := 12642
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6652/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/t26/subtitleE.html"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC subtitle E"]

def «US:6656#17.0» : Site where
  address := ⟨"US:6656", 17, 0⟩
  digest := "7b2b5b5a51da436c7ef5a4e058d8fd0d7bd059ac8ee5a4390fe62d84aea2b20f"
  locator := "US:6656/c"
  words := "For purposes of this subsection, the term “employment taxes” means the taxes imposed by subtitle C."
  message := "Subtitle C"
  sample := "credits-us-6656"
  replay := 12647
  basis := "§6656(c) 取 Subtitle C 的工资、铁路、失业与第 24 章源泉扣缴税。核对 §7430 净资产、雇员人数、及时申报、无意、首次缴税季度或频率变更的首笔，再看是否获准。首次误交部长另按 (d) 处理。原例有权减免而未获准，仍按 15% 收 3,000 美元。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6656/", "https://uscode.house.gov/us/usc/119-142/t26/s7430/", "https://www.irs.gov/publications/p15", "https://uscode.house.gov/us/usc/t26/subtitleC.html", "https://uscode.house.gov/us/usc/119-142/t28/s2412/"]
  lemma := "TaxLaw.ReviewCorporate.first_quarter_size_and_grant"
  rule := TaxLaw.ReviewCorporate.employmentDeposit

def «US:6659#3.0» : Site where
  address := ⟨"US:6659", 3, 0⟩
  digest := "43297a98021bf306db763a6e3d95bbdc9ea9392d0f043feede048c94a706aec9"
  locator := "US:6659/b/1"
  words := "The term “eligible child” has the meaning given such term under section 6434."
  message := "§6434"
  sample := "credits-us-6659"
  replay := 12613
  basis := "按选择年度的亲属关系、同住日、年龄、供养及多人申报顺序落实 §152(c)，再核 §6434(c) 的出生年度、国籍和先前选择。按 2026 年 3 月拟议规章另核预期家庭事实、待处理的先前选择和号码在选择日前合规签发的事实。漏填已签发的合规号码会阻却付款。若两种资格解释改变罚额，列出两项数额并保留法律判断。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6659/", "https://uscode.house.gov/us/usc/119-142/t26/s6434/", "https://uscode.house.gov/us/usc/119-142/t26/s152/", "https://uscode.house.gov/us/usc/119-142/t26/s24/", "https://uscode.house.gov/us/usc/119-142/t26/s6662/", "https://www.irs.gov/irm/part20/irm_20-001-008r", "https://www.irs.gov/instructions/i4547", "https://www.irs.gov/irb/2026-13_IRB", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm"]
  lemma := "TaxLaw.ReviewCorporate.payment_and_child_eligibility"
  rule := TaxLaw.ReviewCorporate.childElectionReview

def «US:6659#4.0» : Site where
  address := ⟨"US:6659", 4, 0⟩
  digest := "43297a98021bf306db763a6e3d95bbdc9ea9392d0f043feede048c94a706aec9"
  locator := "US:6659/b/2"
  words := "The terms “negligence” and “disregard” have the same meaning as when such terms are used in section 6662."
  message := "§6662"
  sample := "credits-us-6659"
  replay := 12613
  basis := "从 2026 纳税年起，仅对不合资格的选择追究 §6659 责任。因疏忽未合理尝试合规，或粗心、鲁莽、故意无视规则，罚 500 美元。因欺诈罚 1,000 美元。原例补入已处理的重复选择和欺诈事实。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6659/", "https://uscode.house.gov/us/usc/119-142/t26/s6434/", "https://uscode.house.gov/us/usc/119-142/t26/s152/", "https://uscode.house.gov/us/usc/119-142/t26/s24/", "https://uscode.house.gov/us/usc/119-142/t26/s6662/", "https://www.irs.gov/irm/part20/irm_20-001-008r", "https://www.irs.gov/instructions/i4547", "https://www.irs.gov/irb/2026-13_IRB", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm"]
  lemma := "TaxLaw.ReviewCorporate.fault_requires_causal_finding"
  rule := TaxLaw.ReviewCorporate.childElectionReview

def «US:668#1.1» : Site where
  address := ⟨"US:668", 1, 1⟩
  digest := "9b4fd163afdd3827d8936becf272fc22eee6e8dfad9caa75a60ce4a1cb61e2d3"
  locator := "US:668/a/1"
  words := "The interest charge determined under this section with respect to any distribution is the amount of interest which would be determined on the partial tax computed under section 667(b) for the period described in paragraph (2) using the rates and the method under section 6621 applicable to underpayments of tax."
  message := "Supply complete interest periods and prior-year computations."
  sample := "income-us-668"
  replay := 11408
  basis := "单笔境外信托累积分配选用实际分配日。接入 1996–2025 各季普通利率及闰年日数，核对完整期间和税额上限。年末分配支持更早的简单利息部分。"
  sources := ["https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section668&num=0&edition=prelim", "https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section667&num=0&edition=prelim", "https://www.irs.gov/instructions/i3520", "https://www.irs.gov/pub/irs-pdf/f3520.pdf", "https://www.irs.gov/irb/2025-48_IRB"]
  lemma := "TaxLaw.TrustEvidence.dated_interest"
  rule := TaxLaw.ReviewEvidence.rule (TaxLaw.TrustEvidence.trust) (TaxLaw.TrustEvidence.yearEnd)

def «US:6689#3.0» : Site where
  address := ⟨"US:6689", 3, 0⟩
  digest := "9ee88919d2a22e6edea52b1a23111ac9a113d3456379662733d8cb2abaa33fe4"
  locator := "US:6689/b"
  words := "For purposes of this section, the term “foreign tax redetermination” means any redetermination for which a notice is required under subsection (c) of section 905 or paragraph (2) of section 404A(g)."
  message := "§§905(c), 404A(g)(2)"
  sample := "credits-us-6689"
  replay := 12621
  basis := "§905(c) 与 Reg. §1.905-3 的退税、拒付、汇差及其他触发事项，或 §404A(g)(2)(B) 的境外递延计划扣除调整，决定通知义务。按适用的法定截止日和实际通知日计算整月或零头。仅计可归因的美国税款差额，合理原因且非故意疏忽免罚。150 美元迟六个月达到 37.50 美元上限。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6689/", "https://uscode.house.gov/us/usc/119-142/t26/s905/", "https://uscode.house.gov/us/usc/119-142/t26/s404A/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol11/xhtml/CFR-2025-title26-vol11-sec1-905-3.html", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol11/xhtml/CFR-2025-title26-vol11-sec1-905-4.html", "https://www.irs.gov/irm/part20/irm_20-001-009", "https://www.irs.gov/instructions/i1116"]
  lemma := "TaxLaw.ReviewCorporate.notice_class_and_month_cap"
  rule := TaxLaw.ReviewCorporate.noticeReview

def «US:6694#20.0» : Site where
  address := ⟨"US:6694", 20, 0⟩
  digest := "1059f517618248944ff413ad68a424df6fbdc19ae28f9918a79e9e6766041071"
  locator := "US:6694/f"
  words := "For definition of tax return preparer, see section 7701(a)(36)."
  message := "§7701(a)(36)"
  sample := "credits-us-6694"
  replay := 12600
  basis := "IRC §7806(a) 规定 see 引文仅供查阅。标准路径指向所引条款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6694/", "https://uscode.house.gov/us/usc/119-142/t26/s7806/", "https://uscode.house.gov/us/usc/119-142/t26/s7701/"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7701/a/36"]

def «US:6695B#15.0» : Site where
  address := ⟨"US:6695B", 15, 0⟩
  digest := "a8a792fe79405a11cc9ffe5bdc885f5798410b59543b1b5759394a9865553d95"
  locator := "US:6695B/d"
  words := "Any term used in this section which is also used in section 7701(a)(52) shall have the meaning given such term in such section."
  message := "§7701(a)(52)"
  sample := "credits-us-6695b"
  replay := 12610
  basis := "按 §7701(a)(51)、(52) 计算修正前后的非受禁实体直接成本占比。区分设施、储能与合格组件，核对门槛、证书及实际导致的 §§45X、45Y、48E 抵免否决，保留知情、少报、单独归因的少缴和合理原因。依公法 §70512(l)(3) 取证书交付日。样例中 40% 改为 37.5%，按下限计 5,000 美元。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6695B/", "https://uscode.house.gov/us/usc/119-142/t26/s7701/", "https://uscode.house.gov/us/usc/119-142/t26/s6662/", "https://uscode.house.gov/us/usc/119-142/t26/s6664/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://www.irs.gov/irb/2026-11_IRB", "https://www.irs.gov/irm/part20/irm_20-001-012"]
  lemma := "TaxLaw.ReviewCorporate.threshold_at_equality_and_strict_understatement"
  rule := TaxLaw.ReviewCorporate.supplierPenaltyReview

def «US:6696#2.0» : Site where
  address := ⟨"US:6696", 2, 0⟩
  digest := "8ecacf6d6ffe64387045c21e86f2d688783006833d5e2124d40d603cb1e8fdb8"
  locator := "US:6696/c"
  words := "Any claim for credit or refund of any penalty paid under section 6694, 6695, 6695A, or 6695B shall be filed in accordance with regulations prescribed by the Secretary."
  message := "Regulated claim"
  sample := "credits-us-6696"
  replay := 12602
  basis := "根据 Reg. §1.6696-1 选择 Form 6118 或 Form 843。按人、发出机关、违法类型、通知编号、附件与最早付款日核查合并申索和期限。§6695B 按一般退款程序和六年期限处理。§6694 的三十日预付特别程序与最终确认无少报后的无期限退还单独计算。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6696/", "https://uscode.house.gov/us/usc/119-142/t26/s6694/", "https://uscode.house.gov/us/usc/119-142/t26/s6695/", "https://uscode.house.gov/us/usc/119-142/t26/s6695A/", "https://uscode.house.gov/us/usc/119-142/t26/s6695B/", "https://uscode.house.gov/us/usc/119-142/t26/s7502/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/xhtml/CFR-2025-title26-vol15-sec1-6696-1.html", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6402-2.pdf#page=1", "https://www.irs.gov/instructions/i843"]
  lemma := "TaxLaw.ReviewCorporate.statutory_periods_and_consolidation"
  rule := TaxLaw.ReviewCorporate.preparerClaimReview

def «US:6702#21.0» : Site where
  address := ⟨"US:6702", 21, 0⟩
  digest := "539147945c8b40502eafa0fd5dae78df7987bc1fe8643a603fc46c9c08cd19e3"
  locator := "US:6702/c"
  words := "The Secretary shall prescribe (and periodically revise) a list of positions which the Secretary has identified as being frivolous for purposes of this subsection. The Secretary shall not include in such list any position that the Secretary determines meets the requirement of section 6662(d)(2)(B)(ii)(II)."
  message := "Prescribed list and reasonable basis"
  sample := "credits-us-6702"
  replay := 12605
  basis := "核对 Notice 2010-33 所列或类似的立场及第 46 类另行发布的指引。部长判定有合理依据的立场不得入表，意图拖延另行判断。区分税表和指定请求，后者据通知、撤回日及假日计算三十日宽限。原例第 30 天撤回免罚。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6702/", "https://uscode.house.gov/us/usc/119-142/t26/s6662/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.irs.gov/pub/irs-drop/n-10-33.pdf", "https://www.irs.gov/pub/irs-drop/rp-12-43.pdf"]
  lemma := "TaxLaw.ReviewCorporate.separate_delay_ground_and_withdrawal"
  rule := TaxLaw.ReviewCorporate.positionListReview

def «US:6710#1.0» : Site where
  address := ⟨"US:6710", 1, 0⟩
  digest := "a99fa2069008e757e165837ec4c97aa41bc926b2c6945824b2b3a01f0cf4f069"
  locator := "US:6710/b"
  words := "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."
  message := "Reasonable cause excluded"
  sample := "credits-us-6710"
  replay := 12626
  basis := "按 §6113 的机构、用途和募款方式判断披露义务，再扣除已证明合理原因的失败。按日合并其余募款，故意日单算当日相关费用的一半与千美元较大者，普通日累计每年最多一万美元。电子书面材料采用 IRS 对发布日的解释。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6710/", "https://uscode.house.gov/us/usc/119-142/t26/s6113/", "https://www.irs.gov/irm/part20/irm_20-001-008r"]
  lemma := "TaxLaw.ReviewCorporate.reasonable_cause_before_daily_cap"
  rule := TaxLaw.ReviewCorporate.fundraiserDays

def «US:6711#12.0» : Site where
  address := ⟨"US:6711", 12, 0⟩
  digest := "c8b26ec222978bed68aabcf16f7f3f32c5e60ce2baf6831300b126565e7373bb"
  locator := "US:6711/c/2"
  words := "The day on which any failure referred to in subsection (a) occurs shall be determined under rules similar to the rules of section 6710(d)."
  message := "Day under §6710"
  sample := "credits-us-6711"
  replay := 12627
  basis := "机构有偿提供政府免费或象征性收费的信息或服务，且故意省略醒目声明，按 §6710(d) 的广播、交邮、分发或来电日合并费用。仅借用计日法。联邦总收费低于 2.50 美元依 IRS 的解释。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6711/", "https://uscode.house.gov/us/usc/119-142/t26/s6710/", "https://www.irs.gov/irm/part20/irm_20-001-008r"]
  lemma := "TaxLaw.ReviewCorporate.intentional_services_charged_by_day"
  rule := TaxLaw.ReviewCorporate.governmentDays

def «US:6713#8.0» : Site where
  address := ⟨"US:6713", 8, 0⟩
  digest := "2d6ca4316760db294cbdb626ab62d8a0cad62eb2b4e4613f3ca8d165eed63b44"
  locator := "US:6713/c"
  words := "The rules of section 7216(b) shall apply for purposes of this section."
  message := "§7216(b) exclusions before counting"
  sample := "credits-us-6713"
  replay := 12607
  basis := "依 §7216(b) 区分法定或法院命令披露、为本人州地税申报使用、执业者质量审查和有效事前书面同意。其他待查规章事由保留缺项。扣除许可行为后，普通与涉及身份犯罪的行为分别按历年累计封顶。45 与 60 次合计 60,000 美元。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6713/", "https://uscode.house.gov/us/usc/119-142/t26/s7216/", "https://uscode.house.gov/us/usc/119-142/t26/s6103/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-7216-2.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-7216-3.pdf"]
  lemma := "TaxLaw.ReviewCorporate.statutory_permissions_and_two_caps"
  rule := TaxLaw.ReviewCorporate.dataDisclosureReview

def «US:6715#12.0» : Site where
  address := ⟨"US:6715", 12, 0⟩
  digest := "dc1a105e88e9b1da9bbe686bd408dd883bbd0ba8a13cf82d66131ffb040ba66d"
  locator := "US:6715/c/2"
  words := "The term “nontaxable use” has the meaning given such term by section 4082(b)."
  message := "§4082(b)"
  sample := "credits-us-6715"
  replay := 12635
  basis := "依规定判断零售通知义务及知识推定，对照实际用途与除外用途计算该项销售或使用罚额。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6715/", "https://uscode.house.gov/us/usc/119-142/t26/s4082/", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-sec48-4082-2.pdf"]
  lemma := "TaxLaw.ReviewCorporate.fuel_uses_and_exception"
  rule := TaxLaw.ReviewCorporate.deliveryNotice false

def «US:6718#2.0» : Site where
  address := ⟨"US:6718", 2, 0⟩
  digest := "2f9c32febb4264c6b8af0f53e75874e9fdc2df2eabc5c191f993bf33684fde05"
  locator := "US:6718/c"
  words := "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."
  message := "Unexcused vessel-months only"
  sample := "credits-us-6718"
  replay := 12637
  basis := "§4101(a)(3) 下应登记的经营者运载应税燃料时须展示凭证。逐次认定合理原因后，按船及历月去重。每月只汇入前月以前含关联方和前身的已罚次数。原来三次计罚共 2,500 美元。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6718/", "https://uscode.house.gov/us/usc/119-142/t26/s4101/", "https://www.irs.gov/irm/part20/irm_20-001-011r"]
  lemma := "TaxLaw.ReviewCorporate.waived_month_changes_repeat_count"
  rule := TaxLaw.ReviewCorporate.displayReview

def «US:6719#4.0» : Site where
  address := ⟨"US:6719", 4, 0⟩
  digest := "76b77cc4a1be7c241c4998ca46df5c0261e498cbfbe89ea4fe027b8ea1af2f5e"
  locator := "US:6719/c"
  words := "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."
  message := "Omit failures excused for reasonable cause"
  sample := "credits-us-6719"
  replay := 12638
  basis := "由 §4101 的经营、登记和所有权变动事实判定首次登记或重新登记义务。每次按首末漏登日推算延续天数，合理原因成立免收。原例延续五日共 15,000 美元。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6719/", "https://uscode.house.gov/us/usc/119-142/t26/s4101/", "https://www.irs.gov/irm/part20/irm_20-001-011r"]
  lemma := "TaxLaw.ReviewCorporate.majority_change_and_cause"
  rule := TaxLaw.ReviewCorporate.registrationLapse

def «US:6721#24.0» : Site where
  address := ⟨"US:6721", 24, 0⟩
  digest := "afe9154c971a2083392707eb032943ce3d897dd79a2a09e9049b387b7419300d"
  locator := "US:6721/c/3/C"
  words := "The Secretary may issue regulations to prevent the abuse of the safe harbor under this paragraph, including regulations providing that this paragraph shall not apply to the extent necessary to prevent any such abuse."
  message := "Regulatory anti-abuse limits"
  sample := "credits-us-6721"
  replay := 12632
  basis := "按逐项美元差、预扣税差、故意忽略及受款人选择等条件执行最终规章。核实选择的时间、适用范围、撤回、配套更正及 30 日合理原因减免，算出年度数量减免前罚款件数。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6721/", "https://uscode.house.gov/us/usc/119-142/t26/s6722/", "https://uscode.house.gov/us/usc/119-142/t26/s6724/", "https://uscode.house.gov/us/usc/119-142/t26/s7502/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.irs.gov/irb/2024-03_IRB"]
  lemma := "TaxLaw.ReviewCorporate.report_errors_and_override"
  rule := TaxLaw.ReviewCorporate.antiabuseReturns false

def «US:6721#30.0» : Site where
  address := ⟨"US:6721", 30, 0⟩
  digest := "afe9154c971a2083392707eb032943ce3d897dd79a2a09e9049b387b7419300d"
  locator := "US:6721/d/2/B"
  words := "For purposes of subparagraph (A), the rules of paragraphs (2) and (3) of section 448(c) shall apply."
  message := "§448(c)(2) and (3)"
  sample := "credits-us-6721"
  replay := 12632
  basis := "取之前至多三个已结束纳税期，经 §52、§414 合并及追溯前身，按合并口径分行减退货折让，年化后以精确分数核对 500 万美元门槛，重算 §6721 和 §6722 的各项罚款。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6721/", "https://uscode.house.gov/us/usc/119-142/t26/s448/", "https://uscode.house.gov/us/usc/119-142/t26/s52/", "https://uscode.house.gov/us/usc/119-142/t26/s414/", "https://uscode.house.gov/us/usc/119-142/t26/s6722/"]
  lemma := "TaxLaw.ReviewCorporate.fractional_cent_over_limit"
  rule := TaxLaw.ReviewCorporate.informationReceipts

def «US:6722#24.0» : Site where
  address := ⟨"US:6722", 24, 0⟩
  digest := "fa0fdc5e0b016afaf6e38bc265570a9249a49a832aafbcd99c1772733bf0a837"
  locator := "US:6722/c/3/C"
  words := "The Secretary may issue regulations to prevent the abuse of the safe harbor under this paragraph, including regulations providing that this paragraph shall not apply to the extent necessary to prevent any such abuse."
  message := "Regulatory anti-abuse limits"
  sample := "credits-us-6722"
  replay := 12633
  basis := "按逐项美元差、预扣税差、故意忽略及受款人选择等条件执行最终规章。核实选择的时间、适用范围、撤回、配套更正及 30 日合理原因减免，算出年度数量减免前罚款件数。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6722/", "https://uscode.house.gov/us/usc/119-142/t26/s6721/", "https://uscode.house.gov/us/usc/119-142/t26/s6724/", "https://uscode.house.gov/us/usc/119-142/t26/s7502/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.irs.gov/irb/2024-03_IRB"]
  lemma := "TaxLaw.ReviewCorporate.both_required_corrections"
  rule := TaxLaw.ReviewCorporate.antiabuseReturns true

def «US:6725#4.0» : Site where
  address := ⟨"US:6725", 4, 0⟩
  digest := "c93a49e24d40740fd09ee1b51a8166692dd84b7118ff98cda5f6d2caa552abde"
  locator := "US:6725/c"
  words := "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."
  message := "Reasonable cause excluded"
  sample := "credits-us-6725"
  replay := 12639
  basis := "按月算 §4101(d) 的电子申报和次月底期限，计入初次书面延期、正式续准和假日。迟报和资料错误分别适用合理原因。及时申报的错报可依 ExSTARS 的 15 天更正期处理，起算事实由适用记录提供。"
  sources := ["https://uscode.house.gov/us/usc/119-142/t26/s6725/", "https://uscode.house.gov/us/usc/119-142/t26/s4101/", "https://uscode.house.gov/us/usc/119-142/t26/s7503/", "https://www.irs.gov/irm/part4/irm_04-024-017", "https://www.irs.gov/businesses/small-businesses-self-employed/exstars-penalties", "https://www.irs.gov/pub/irs-wd/1012034.pdf#page=1", "https://www.irs.gov/instructions/i720to"]
  lemma := "TaxLaw.ReviewCorporate.two_reporting_failures_waived_individually"
  rule := TaxLaw.ReviewCorporate.facilityReport

def «US:6803#1.0» : Site where
  address := ⟨"US:6803", 1, 0⟩
  digest := "261737c76e5fad1c5faf96f41499117ecccea8bdb8a9c481948487849257cac3"
  locator := "US:6803/b"
  words := "The Secretary may from time to time make such regulations as he may find necessary to insure the safekeeping or prevent the illegal use of all adhesive stamps referred to in paragraph (2) of section 6802."
  message := "Safekeeping regulations"
  sample := "credits-us-6803"
  replay := 12797
  basis := "核对 §6802(2) 指定国库存放机构销售的胶粘印花和部长就保管、防止非法使用所作的必要性认定，返回订规权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6803", "https://www.govinfo.gov/link/uscode/26/6802"]
  lemma := "TaxLaw.ReviewFederal.stamp_depositary_required"
  rule := TaxLaw.ReviewFederal.stampRegulations

def «US:6808#0.0» : Site where
  address := ⟨"US:6808", 0, 0⟩
  digest := "0e7529af50bb5afbd7c2486617d357e5966e58d9b6c861a9748ddfda417c7ce5"
  locator := "US:6808"
  words := "For special provisions on stamps relating to—"
  message := "chapter 51"
  sample := "credits-us-6808"
  replay := 12799
  basis := "总句依次列出三项 see 索引。各项义务由相应章规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6808", "https://www.govinfo.gov/link/uscode/26/7806"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC ch. 51", "26 USC ch. 53", "26 USC ch. 52"]

def «US:6808#1.0» : Site where
  address := ⟨"US:6808", 1, 0⟩
  digest := "0e7529af50bb5afbd7c2486617d357e5966e58d9b6c861a9748ddfda417c7ce5"
  locator := "US:6808/1"
  words := "Distilled spirits and fermented liquors, see chapter 51."
  message := "chapter 51"
  sample := "credits-us-6808"
  replay := 12799
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。26 USC ch. 51 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6808", "https://www.govinfo.gov/link/uscode/26/7806"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC ch. 51"]

def «US:6851#10.0» : Site where
  address := ⟨"US:6851", 10, 0⟩
  digest := "82b446ce97f28584a80899bc6ec8b19e2c30a20dea3fffbfc8c31ba85abe6dbd"
  locator := "US:6851/f/1"
  words := "For provisions permitting immediate levy in case of jeopardy, see section 6331(a)."
  message := "6331(a)"
  sample := "credits-us-6851"
  replay := 12787
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6331/a 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6851", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6331"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6331/a"]

def «US:6851#11.0» : Site where
  address := ⟨"US:6851", 11, 0⟩
  digest := "82b446ce97f28584a80899bc6ec8b19e2c30a20dea3fffbfc8c31ba85abe6dbd"
  locator := "US:6851/f/2"
  words := "For provisions relating to the review of jeopardy, see section 7429."
  message := "7429"
  sample := "credits-us-6851"
  replay := 12787
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7429 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6851", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7429"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7429"]

def «US:6852#7.0» : Site where
  address := ⟨"US:6852", 7, 0⟩
  digest := "449631c0e1e0a97f4ddafc4d47f9e2708c762d204f42f6d4574efd03828fde9f"
  locator := "US:6852/b/1"
  words := "For purposes of this section, the terms “section 501(c)(3) organization”, “political expenditure”, and “organization manager” have the respective meanings given to such terms by section 4955."
  message := "§4955"
  sample := "credits-us-6852"
  replay := 12788
  basis := "按 §4955(d)、(f) 核对撇开支出的公益组织身份、直接干预竞选或助选组织的指定费用。职工须对该笔费用有权或有责才作经理。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6852", "https://www.govinfo.gov/link/uscode/26/4955", "https://www.govinfo.gov/link/uscode/26/501"]
  lemma := "TaxLaw.ReviewFederal.control_alone_insufficient"
  rule := TaxLaw.ReviewFederal.charitySpending true

def «US:6861#7.0» : Site where
  address := ⟨"US:6861", 7, 0⟩
  digest := "6c20842f46d2d34c2ff976219f4067c6da10fb4342602a40fd2dc000d264f145"
  locator := "US:6861/h/1"
  words := "For the effect of the furnishing of security for payment, see section 6863."
  message := "6863"
  sample := "credits-us-6861"
  replay := 12789
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6863 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6861", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6863"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6863"]

def «US:6861#8.0» : Site where
  address := ⟨"US:6861", 8, 0⟩
  digest := "6c20842f46d2d34c2ff976219f4067c6da10fb4342602a40fd2dc000d264f145"
  locator := "US:6861/h/2"
  words := "For provision permitting immediate levy in case of jeopardy, see section 6331(a)."
  message := "6331(a)"
  sample := "credits-us-6861"
  replay := 12789
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6331/a 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6861", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6331"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6331/a"]

def «US:6862#1.0» : Site where
  address := ⟨"US:6862", 1, 0⟩
  digest := "1486025d17aa80dc9c04b86b20ba7ac0664300cb0a8ed94cc6ae044852e4c058"
  locator := "US:6862/b"
  words := "For provision permitting immediate levy in case of jeopardy, see section 6331(a)."
  message := "§6331(a)"
  sample := "credits-us-6862"
  replay := 12790
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6331/a 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6862", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6331"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6331/a"]

def «US:6873#1.0» : Site where
  address := ⟨"US:6873", 1, 0⟩
  digest := "ed24b9a028b580a3166b004e2ea11e2a992dfc7f1b645f5084bd8993084fb991"
  locator := "US:6873/b/1"
  words := "For suspension of running of period of limitations on collection, see section 6503(b)."
  message := "6503(b)"
  sample := "credits-us-6873"
  replay := 12794
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6503/b 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6873", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6503"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6503/b"]

def «US:6873#2.0» : Site where
  address := ⟨"US:6873", 2, 0⟩
  digest := "ed24b9a028b580a3166b004e2ea11e2a992dfc7f1b645f5084bd8993084fb991"
  locator := "US:6873/b/2"
  words := "For extension of time for payment, see section 6161(c)."
  message := "6161(c)"
  sample := "credits-us-6873"
  replay := 12794
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6161/c 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6873", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6161"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6161/c"]

def «US:6901#20.0» : Site where
  address := ⟨"US:6901", 20, 0⟩
  digest := "485cefaa4a7b4508d21112a6f33f8aa84bf1b760605817899603ea629eb386d0"
  locator := "US:6901/i"
  words := "For extensions of time by reason of armed service in a combat zone, see section 7508."
  message := "§7508"
  sample := "credits-us-6901"
  replay := 12805
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7508 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/6901", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7508"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7508"]

def «US:7001#1.0» : Site where
  address := ⟨"US:7001", 1, 0⟩
  digest := "839c7a63a757c7166e18020d4563b7d404b675e6d5a903012315affe000033e7"
  locator := "US:7001/b"
  words := "For penalty for failure to obtain the license provided for in this section, see section 7231."
  message := "§7231"
  sample := "credits-us-7001"
  replay := 12800
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7231 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7001", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7231"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7231"]

def «US:7012#0.0» : Site where
  address := ⟨"US:7012", 0, 0⟩
  digest := "fed3362c53b12407a879cb4f157c7b7a02b4b02c0a66e5f3045d79f1d15ce26c"
  locator := "US:7012/1"
  words := "For provisions relating to registration in connection with firearms, see sections 5802, 5841, and 5861."
  message := "5802, 5841, and 5861"
  sample := "credits-us-7012"
  replay := 12802
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:5802、US:5841、US:5861 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7012", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/5802", "https://www.govinfo.gov/link/uscode/26/5841", "https://www.govinfo.gov/link/uscode/26/5861"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:5802", "US:5841", "US:5861"]

def «US:7103#0.0» : Site where
  address := ⟨"US:7103", 0, 0⟩
  digest := "ebd32458103939cfa61b1e283334f80f34b47df399158db035cd30d39f99b7fd"
  locator := "US:7103/a/1"
  words := "For bond where time to pay tax or deficiency has been extended, see section 6165."
  message := "6165"
  sample := "credits-us-7103"
  replay := 12804
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6165 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7103", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6165"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6165"]

def «US:7122#14.0» : Site where
  address := ⟨"US:7122", 14, 0⟩
  digest := "ee2d99ec24b5a996d86f3c33dbc888ffb5734ccc8d8ea149148875fd49ff439a"
  locator := "US:7122/d/1"
  words := "The Secretary shall prescribe guidelines for officers and employees of the Internal Revenue Service to determine whether an offer-in-compromise is adequate and should be accepted to resolve a dispute."
  message := "Adequacy guidelines"
  sample := "credits-us-7122"
  replay := 12810
  basis := "部长须制定和解要约受理准则并公布全国和地方生活费用标准。准则还须要求按个人实际情况考察适用性。基本收支事实缺失时保留这些义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7122"]
  lemma := "TaxLaw.ReviewFederal.unknown_living_expenses_retain_duties"
  rule := TaxLaw.ReviewFederal.livingAllowance

def «US:7122#15.0» : Site where
  address := ⟨"US:7122", 15, 0⟩
  digest := "ee2d99ec24b5a996d86f3c33dbc888ffb5734ccc8d8ea149148875fd49ff439a"
  locator := "US:7122/d/2/A"
  words := "In prescribing guidelines under paragraph (1), the Secretary shall develop and publish schedules of national and local allowances designed to provide that taxpayers entering into a compromise have an adequate means to provide for basic living expenses."
  message := "National and local schedules, individualized basic living needs"
  sample := "credits-us-7122"
  replay := 12810
  basis := "部长须制定和解要约受理准则并公布全国和地方生活费用标准。准则还须要求按个人实际情况考察适用性。基本收支事实缺失时保留这些义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7122"]
  lemma := "TaxLaw.ReviewFederal.unknown_living_expenses_retain_duties"
  rule := TaxLaw.ReviewFederal.livingAllowance

def «US:7122#16.0» : Site where
  address := ⟨"US:7122", 16, 0⟩
  digest := "ee2d99ec24b5a996d86f3c33dbc888ffb5734ccc8d8ea149148875fd49ff439a"
  locator := "US:7122/d/2/B"
  words := "The guidelines shall provide that officers and employees of the Internal Revenue Service shall determine, on the basis of the facts and circumstances of each taxpayer, whether the use of the schedules published under subparagraph (A) is appropriate and shall not use the schedules to the extent such use would result in the taxpayer not having adequate means to provide for basic living expenses."
  message := "National and local schedules, individualized basic living needs"
  sample := "credits-us-7122"
  replay := 12810
  basis := "将使用标准后的生活资金和有据的基本生活费用按月对照，有缺口时在该范围内不得套用标准。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7122"]
  lemma := "TaxLaw.ReviewFederal.shortfall_exact"
  rule := TaxLaw.ReviewFederal.livingAllowance

def «US:7213#8.0» : Site where
  address := ⟨"US:7213", 8, 0⟩
  digest := "28b6d772c4161e13b97d4fd1390138278b95568d3e0f3bfa2cf7a13e08ae936a"
  locator := "US:7213/e/1"
  words := "For penalty for disclosure or use of information by preparers of returns, see section 7216."
  message := "§7216"
  sample := "credits-us-7213"
  replay := 12817
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7216 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7213", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7216"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7216"]

def «US:7213#9.0» : Site where
  address := ⟨"US:7213", 9, 0⟩
  digest := "28b6d772c4161e13b97d4fd1390138278b95568d3e0f3bfa2cf7a13e08ae936a"
  locator := "US:7213/e/2"
  words := "For penalties for disclosure of confidential information by any officer or employee of the United States or any department or agency thereof, see 18 U.S.C. 1905 ."
  message := "18 USC §1905"
  sample := "credits-us-7213"
  replay := 12817
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。18 USC 1905 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7213", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/18/1905"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["18 USC 1905"]

def «US:7213A#7.0» : Site where
  address := ⟨"US:7213A", 7, 0⟩
  digest := "ddaf7c9824d2ff8e77864e63b4ac0c67ddb8e142a91fe9340993751fcb41c6e0"
  locator := "US:7213A/c"
  words := "For purposes of this section, the terms “inspect”, “return”, and “return information” have the respective meanings given such terms by section 6103(b)."
  message := "§6103"
  sample := "credits-us-7213a"
  replay := 12825
  basis := "根据 §6103(b)(1)、(2)、(7) 核对申报材料、财政部数据、非公开裁定及定价或终局协议，排除无法识别纳税人的数据，并判定是否发生查阅。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7213A", "https://www.govinfo.gov/link/uscode/26/6103", "https://www.govinfo.gov/link/uscode/26/6110", "https://www.govinfo.gov/link/uscode/26/7121"]
  lemma := "TaxLaw.ReviewFederal.anonymous_information_excluded"
  rule := TaxLaw.ReviewFederal.inspectDefinition

def «US:7214#12.0» : Site where
  address := ⟨"US:7214", 12, 0⟩
  digest := "3fdf40ae9564636860578f34d0b3510b33a267d78bea474cd9d53208ae833340"
  locator := "US:7214/c"
  words := "For penalty on collecting or disbursing officers trading in public funds or debts or property, see 18 U.S.C. 1901 ."
  message := "18 USC §1901"
  sample := "credits-us-7214"
  replay := 12818
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。18 USC 1901 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7214", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/18/1901"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["18 USC 1901"]

def «US:7272#1.0» : Site where
  address := ⟨"US:7272", 1, 0⟩
  digest := "69456c02235de6674d8c589fdc38eb92ba9014c9899248836ddb7805a67de392"
  locator := "US:7272/b"
  words := "For provisions relating to persons required by this title to register, see sections 4101, 4412, and 7011."
  message := "§§4101, 4412, 7011"
  sample := "credits-us-7272"
  replay := 12823
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:4101、US:4412、US:7011 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7272", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/4101", "https://www.govinfo.gov/link/uscode/26/4412", "https://www.govinfo.gov/link/uscode/26/7011"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:4101", "US:4412", "US:7011"]

def «US:7323#2.1» : Site where
  address := ⟨"US:7323", 2, 1⟩
  digest := "98c49088f547281de9b5199d5243c13d2702a7d9a20716347f98a55521d09747"
  locator := "US:7323/c"
  words := "The cost of seizure made before process issues shall be taxable by the court."
  message := "Taxable pre-process seizure costs only"
  sample := "credits-us-7323"
  replay := 12828
  basis := "输入扣押相对发出法院令状的时间和扣押费用，限于事前扣押时法院可核定诉讼费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7323"]
  lemma := "TaxLaw.ReviewFederal.later_seizure_outside_cost_clause"
  rule := TaxLaw.ReviewFederal.processCosts

def «US:7324#7.0» : Site where
  address := ⟨"US:7324", 7, 0⟩
  digest := "50203cf1782d90024f0d735e922e0a6518b2220e6e966d4e7b41b0885b4dda26"
  locator := "US:7324/5"
  words := "For provisions relating to form and sureties on bonds, see section 7101."
  message := "§7101"
  sample := "credits-us-7324"
  replay := 12829
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7101 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7324", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7101"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7101"]

def «US:7328#0.0» : Site where
  address := ⟨"US:7328", 0, 0⟩
  digest := "b57d34c1695ae3dd33f2b4973ce29f8bd8a3f623288cd8d0eae50b06d329fd27"
  locator := "US:7328/1"
  words := "For the issuance of certificates of probable cause relieving officers making seizures of responsibility for damages, see 28 U. S. C. 2465."
  message := "28 U. S. C. 2465"
  sample := "credits-us-7328"
  replay := 12831
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 2465 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7328", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/2465"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 2465"]

def «US:7345#24.0» : Site where
  address := ⟨"US:7345", 24, 0⟩
  digest := "3f43c766d7b8817b3612f2f619f8fb599f8812a5c618a72f7c60c3b054737028"
  locator := "US:7345/g"
  words := "A certification under subsection (a) or reversal of certification under subsection (c) may only be delegated by the Commissioner of Internal Revenue to the Deputy Commissioner for Services and Enforcement, or the Commissioner of an operating division, of the Internal Revenue Service."
  message := "Deputy Commissioner for Services and Enforcement or operating division commissioner"
  sample := "credits-us-7345"
  replay := 12833
  basis := "核对 IRS 局长本人或由其直接授权的执法与服务副局长、业务部门局长作出或撤销严重欠税证明的权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7345"]
  lemma := "TaxLaw.ReviewFederal.no_passport_subdelegation"
  rule := TaxLaw.ReviewFederal.certificationOfficer

def «US:7402#5.0» : Site where
  address := ⟨"US:7402", 5, 0⟩
  digest := "ca23c4877bef7ae80dcaf2b4fa7edd8c24104d66c4ffa36a4f738d1f2606fae5"
  locator := "US:7402/f"
  words := "For general jurisdiction of the district courts of the United States in civil actions involving internal revenue, see section 1340 of title 28 of the United States Code."
  message := "28 USC §1340"
  sample := "credits-us-7402"
  replay := 12834
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 1340 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7402", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/1340"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 1340"]

def «US:7409#10.0» : Site where
  address := ⟨"US:7409", 10, 0⟩
  digest := "2d9bfed0cc3ea0a250a25c6f233f2b4e497cecff257d4e9f04e4d4e2b6b9b49d"
  locator := "US:7409/c"
  words := "For purposes of this section, the terms “section 501(c)(3) organization” and “political expenditures” have the respective meanings given to such terms by section 4955."
  message := "§4955"
  sample := "credits-us-7409"
  replay := 12838
  basis := "§4955(d)、(f) 的公益身份和政治支出定义，包含候选人控制并主要用来助选的组织。起诉和禁制令本身仍须满足 §7409(a)、(b)。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7409", "https://www.govinfo.gov/link/uscode/26/4955", "https://www.govinfo.gov/link/uscode/26/501"]
  lemma := "TaxLaw.ReviewFederal.control_alone_insufficient"
  rule := TaxLaw.ReviewFederal.charitySpending false

def «US:7410#0.0» : Site where
  address := ⟨"US:7410", 0, 0⟩
  digest := "34424582a2fbf7282ace6aab1f1dc23a32232b4415383763ff6067ca35666e0b"
  locator := "US:7410/1"
  words := "For provisions for collecting taxes in general, see chapter 64."
  message := "chapter 64"
  sample := "credits-us-7410"
  replay := 12839
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。26 USC ch. 64 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7410", "https://www.govinfo.gov/link/uscode/26/7806"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC ch. 64"]

def «US:7422#20.0» : Site where
  address := ⟨"US:7422", 20, 0⟩
  digest := "15136a588f35b4af9da8efe9f6a3eb3ccd92471bf5453aadeb0312f081a8b9ea"
  locator := "US:7422/k/1"
  words := "For provisions relating generally to claims for refund or credit, see chapter 65 (relating to abatements, credit, and refund) and chapter 66 (relating to limitations)."
  message := "chapter 65 (relating to abatements, credit, and refund) and chapter 66 (relating to limitations)"
  sample := "credits-us-7422"
  replay := 12850
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。26 USC ch. 65、26 USC ch. 66 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7422", "https://www.govinfo.gov/link/uscode/26/7806"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC ch. 65", "26 USC ch. 66"]

def «US:7422#21.0» : Site where
  address := ⟨"US:7422", 21, 0⟩
  digest := "15136a588f35b4af9da8efe9f6a3eb3ccd92471bf5453aadeb0312f081a8b9ea"
  locator := "US:7422/k/2"
  words := "For duty of United States attorneys to defend suits, see section 507 of Title 28 of the United States Code."
  message := "507 of Title 28 of the United States Code"
  sample := "credits-us-7422"
  replay := 12850
  basis := "§7422(k)(2) 指旧 28 USC §507。联邦检察官办理美国政府民事诉讼及就税员职务行为、缴入国库的征款出庭的职责现见 §547(2)、(3)。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7422", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/547"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 507 (former)", "28 USC 547(2)", "28 USC 547(3)"]

def «US:7422#22.0» : Site where
  address := ⟨"US:7422", 22, 0⟩
  digest := "15136a588f35b4af9da8efe9f6a3eb3ccd92471bf5453aadeb0312f081a8b9ea"
  locator := "US:7422/k/3"
  words := "For jurisdiction of United States district courts, see section 1346 of Title 28 of the United States Code."
  message := "1346 of Title 28 of the United States Code"
  sample := "credits-us-7422"
  replay := 12850
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 1346 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7422", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/1346"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 1346"]

def «US:7422#23.0» : Site where
  address := ⟨"US:7422", 23, 0⟩
  digest := "15136a588f35b4af9da8efe9f6a3eb3ccd92471bf5453aadeb0312f081a8b9ea"
  locator := "US:7422/k/4"
  words := "For payment by the Treasury of judgments against internal revenue officers or employees, upon certificate of probable cause, see section 2006 of Title 28 of the United States Code."
  message := "2006 of Title 28 of the United States Code"
  sample := "credits-us-7422"
  replay := 12850
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 2006 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7422", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/2006"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 2006"]

def «US:7423#0.0» : Site where
  address := ⟨"US:7423", 0, 0⟩
  digest := "23fac1b66b0166d50d923382761bc9abd1618048d1d228989385d957ca83b4f0"
  locator := "US:7423"
  words := "The Secretary, subject to regulations prescribed by the Secretary, is authorized to repay—"
  message := "Repayment regulations"
  sample := "credits-us-7423"
  replay := 12841
  basis := "复用原法院追偿金额和费用，核对联邦官员或雇员身份、征税追偿或正当履职损害赔偿，计算受财政部规章约束的偿还权限及总额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7423"]
  lemma := "TaxLaw.ReviewFederal.officer_recovery_single_count"
  rule := TaxLaw.ReviewFederal.officerRepayment

def «US:7426#27.0» : Site where
  address := ⟨"US:7426", 27, 0⟩
  digest := "1c879dee5cc133f89e9f09c8b2eca6ff4d4d52055b44f0128ba3f3686ad54dbd"
  locator := "US:7426/h/2"
  words := "The rules of section 7433(d) shall apply for purposes of this subsection."
  message := "§7433(d)"
  sample := "credits-us-7426"
  replay := 12852
  basis := "对第三方损害请求适用 §7433(d) 的穷尽行政救济、损失减轻和两年期限。复用原模型扣除已获款、加诉讼成本，按过失或故意等适用赔偿上限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7426", "https://www.govinfo.gov/link/uscode/26/7433", "https://www.irs.gov/irm/part25/irm_25-003-003"]
  lemma := "TaxLaw.ReviewFederal.two_year_window_and_no_double_recovery"
  rule := TaxLaw.ReviewFederal.levyDamages

def «US:7426#28.0» : Site where
  address := ⟨"US:7426", 28, 0⟩
  digest := "1c879dee5cc133f89e9f09c8b2eca6ff4d4d52055b44f0128ba3f3686ad54dbd"
  locator := "US:7426/h/3"
  words := "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code."
  message := "31 USC §1304"
  sample := "credits-us-7426"
  replay := 12852
  basis := "按条文指定的判决基金核对终局金钱判决、裁给或授权和解，查有无其他拨款及财政部核准，合计本金与法定利息、费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7426", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund false

def «US:7426#29.0» : Site where
  address := ⟨"US:7426", 29, 0⟩
  digest := "1c879dee5cc133f89e9f09c8b2eca6ff4d4d52055b44f0128ba3f3686ad54dbd"
  locator := "US:7426/i"
  words := "For period of limitation, see section 6532(c)."
  message := "§6532(c)"
  sample := "credits-us-7426"
  replay := 12852
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6532/c 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7426", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6532"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6532/c"]

def «US:7429#4.0» : Site where
  address := ⟨"US:7429", 4, 0⟩
  digest := "e6a9f763154ec3835c741db770f2c6f83fe997df83218a2eec3cad488f15f877"
  locator := "US:7429/a/3/A"
  words := "whether or not—"
  message := "Reasonableness of assessment"
  sample := "credits-us-7429"
  replay := 12842
  basis := "按复核申请的时间和征管措施确定行政复核义务和诉讼举证责任。部长须审查评税是否合理及金额是否适当。对 §6852 单列 (a)(1)、(g) 与 (a)(3)、(b)(3) 列举范围的差异。合理性结论仍由主管机关或法院作出。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7429", "https://www.govinfo.gov/link/uscode/26/6851", "https://www.govinfo.gov/link/uscode/26/6861", "https://www.govinfo.gov/link/uscode/26/6862", "https://www.govinfo.gov/link/uscode/26/6852", "https://www.irs.gov/irm/part5/irm_05-017-015"]
  lemma := "TaxLaw.ReviewFederal.levy_has_no_assessment_amount_issue"
  rule := TaxLaw.ReviewFederal.assessmentReview

def «US:7429#5.0» : Site where
  address := ⟨"US:7429", 5, 0⟩
  digest := "e6a9f763154ec3835c741db770f2c6f83fe997df83218a2eec3cad488f15f877"
  locator := "US:7429/a/3/A/i"
  words := "the making of the assessment under section 6851, 6861, or 6862, as the case may be, is reasonable under the circumstances, and"
  message := "Reasonableness of assessment"
  sample := "credits-us-7429"
  replay := 12842
  basis := "按复核申请的时间和征管措施确定行政复核义务和诉讼举证责任。部长须审查评税是否合理及金额是否适当。对 §6852 单列 (a)(1)、(g) 与 (a)(3)、(b)(3) 列举范围的差异。合理性结论仍由主管机关或法院作出。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7429", "https://www.govinfo.gov/link/uscode/26/6851", "https://www.govinfo.gov/link/uscode/26/6861", "https://www.govinfo.gov/link/uscode/26/6862", "https://www.govinfo.gov/link/uscode/26/6852", "https://www.irs.gov/irm/part5/irm_05-017-015"]
  lemma := "TaxLaw.ReviewFederal.levy_has_no_assessment_amount_issue"
  rule := TaxLaw.ReviewFederal.assessmentReview

def «US:7429#6.0» : Site where
  address := ⟨"US:7429", 6, 0⟩
  digest := "e6a9f763154ec3835c741db770f2c6f83fe997df83218a2eec3cad488f15f877"
  locator := "US:7429/a/3/A/ii"
  words := "the amount so assessed or demanded as a result of the action taken under section 6851, 6861, or 6862 is appropriate under the circumstances, or"
  message := "Appropriate amount"
  sample := "credits-us-7429"
  replay := 12842
  basis := "按复核申请的时间和征管措施确定行政复核义务和诉讼举证责任。部长须审查评税是否合理及金额是否适当。对 §6852 单列 (a)(1)、(g) 与 (a)(3)、(b)(3) 列举范围的差异。合理性结论仍由主管机关或法院作出。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7429", "https://www.govinfo.gov/link/uscode/26/6851", "https://www.govinfo.gov/link/uscode/26/6861", "https://www.govinfo.gov/link/uscode/26/6862", "https://www.govinfo.gov/link/uscode/26/6852", "https://www.irs.gov/irm/part5/irm_05-017-015"]
  lemma := "TaxLaw.ReviewFederal.levy_has_no_assessment_amount_issue"
  rule := TaxLaw.ReviewFederal.assessmentReview

def «US:7429#22.0» : Site where
  address := ⟨"US:7429", 22, 0⟩
  digest := "e6a9f763154ec3835c741db770f2c6f83fe997df83218a2eec3cad488f15f877"
  locator := "US:7429/d"
  words := "For purposes of this section, Saturday, Sunday, or a legal holiday in the District of Columbia shall not be counted as the last day of any period."
  message := "Weekends and DC holidays"
  sample := "credits-us-7429"
  replay := 12842
  basis := "输入未经顺延的末日与哥伦比亚特区法定假日，跳过连续周末、假日直到下一可用日。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7429"]
  lemma := "TaxLaw.ReviewFederal.memorial_day_after_weekend"
  rule := TaxLaw.ReviewFederal.dcDeadlines

def «US:7429#23.0» : Site where
  address := ⟨"US:7429", 23, 0⟩
  digest := "e6a9f763154ec3835c741db770f2c6f83fe997df83218a2eec3cad488f15f877"
  locator := "US:7429/e/1"
  words := "A civil action in a district court under subsection (b) shall be commenced only in the judicial district described in section 1402(a)(1) or (2) of title 28, United States Code."
  message := "28 USC §1402(a)"
  sample := "credits-us-7429"
  replay := 12842
  basis := "根据住所或公司主要营业地、主要办事处、代理机构所在联邦司法区核验初始管辖。公司在国内无该等地点时依次查收取申报的机构所在地和未申报者的哥伦比亚特区。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7429", "https://www.govinfo.gov/link/uscode/28/1402"]
  lemma := "TaxLaw.ReviewFederal.corporate_office_preempts_return_district"
  rule := TaxLaw.ReviewFederal.reviewVenue

def «US:7430#10.0» : Site where
  address := ⟨"US:7430", 10, 0⟩
  digest := "e90809b893f33f710b7bc52c2327c0ddfbc37b18dc16350381aeefeab7d7d1d9"
  locator := "US:7430/c/1/B"
  words := "based upon prevailing market rates for the kind or quality of services furnished—"
  message := "Market rates"
  sample := "credits-us-7430"
  replay := 12859
  basis := "对一种服务按实际费用、市价、专家上限和律师年度上限逐项比较。律师特别费率、免费服务收款人和法院对研究必要性的认定另列。2025 和 2026 标准律师上限分别为每小时 250、260 美元。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7430", "https://www.irs.gov/irb/2024-45_IRB", "https://www.irs.gov/irb/2025-45_IRB"]
  lemma := "TaxLaw.ReviewFederal.market_and_published_rates"
  rule := TaxLaw.ReviewFederal.courtServiceCharge

def «US:7430#35.0» : Site where
  address := ⟨"US:7430", 35, 0⟩
  digest := "e90809b893f33f710b7bc52c2327c0ddfbc37b18dc16350381aeefeab7d7d1d9"
  locator := "US:7430/c/4/D"
  words := "In applying the requirements of section 2412(d)(2)(B) of title 28 , United States Code, for purposes of subparagraph (A)(ii) of this paragraph—"
  message := "28 USC §2412(d)(2)(B)"
  sample := "credits-us-7430"
  replay := 12859
  basis := "在法定测量日按资产和负债核对个人与企业限额。夫妻同报分担或各付费用依规章分别计算。遗产取死亡日，信托取争议最后年度末。公益机构和特定合作社仍受 500 人限制。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7430", "https://www.govinfo.gov/link/uscode/28/2412", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-7430-5.pdf"]
  lemma := "TaxLaw.ReviewFederal.personal_joint_and_exempt_limits"
  rule := TaxLaw.ReviewFederal.wealthLimits

def «US:7430#55.0» : Site where
  address := ⟨"US:7430", 55, 0⟩
  digest := "e90809b893f33f710b7bc52c2327c0ddfbc37b18dc16350381aeefeab7d7d1d9"
  locator := "US:7430/d/1"
  words := "An award for reasonable administrative costs shall be payable out of funds appropriated under section 1304 of title 31 , United States Code."
  message := "31 USC §1304"
  sample := "credits-us-7430"
  replay := 12859
  basis := "按条文指定的判决基金核对终局金钱判决、裁给或授权和解，查有无其他拨款及财政部核准，合计本金与法定利息、费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7430", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund false

def «US:7430#56.0» : Site where
  address := ⟨"US:7430", 56, 0⟩
  digest := "e90809b893f33f710b7bc52c2327c0ddfbc37b18dc16350381aeefeab7d7d1d9"
  locator := "US:7430/d/2"
  words := "An award for reasonable litigation costs shall be payable in the case of the Tax Court in the same manner as such an award by a district court."
  message := "Payment as judgment of court"
  sample := "credits-us-7430"
  replay := 12859
  basis := "税务法院的合理诉讼费用依地区法院同样的程序支付。核对基金支付条件后合计已裁给金额和授权利息费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7430", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund true

def «US:7431#19.0» : Site where
  address := ⟨"US:7431", 19, 0⟩
  digest := "0a25053ec8db858bcdb94c810fdf46a9e8432c0ef4b4a6440cc9edb84b1efc5d"
  locator := "US:7431/f"
  words := "For purposes of this section, the terms “inspect”, “inspection”, “return”, and “return information” have the respective meanings given such terms by section 6103(b)."
  message := "§6103(b)"
  sample := "credits-us-7431"
  replay := 12844
  basis := "根据 §6103(b)(1)、(2)、(7) 核对申报材料、财政部数据、非公开裁定及定价或终局协议，排除无法识别纳税人的数据，并判定是否发生查阅。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7431", "https://www.govinfo.gov/link/uscode/26/6103", "https://www.govinfo.gov/link/uscode/26/6110", "https://www.govinfo.gov/link/uscode/26/7121"]
  lemma := "TaxLaw.ReviewFederal.anonymous_information_excluded"
  rule := TaxLaw.ReviewFederal.inspectDefinition

def «US:7432#4.0» : Site where
  address := ⟨"US:7432", 4, 0⟩
  digest := "912b3fa56d40e4788c35d8f8656a1404a7447ec9c7f38d162b6545187cc8935a"
  locator := "US:7432/c"
  words := "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code."
  message := "31 USC §1304"
  sample := "credits-us-7432"
  replay := 12845
  basis := "按条文指定的判决基金核对终局金钱判决、裁给或授权和解，查有无其他拨款及财政部核准，合计本金与法定利息、费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7432", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund false

def «US:7432#8.0» : Site where
  address := ⟨"US:7432", 8, 0⟩
  digest := "912b3fa56d40e4788c35d8f8656a1404a7447ec9c7f38d162b6545187cc8935a"
  locator := "US:7432/e"
  words := "The Secretary shall by regulation prescribe reasonable procedures for a taxpayer to notify the Secretary of the failure to release a lien under section 6325 on property of the taxpayer."
  message := "Procedure for notice of release failure"
  sample := "credits-us-7432"
  replay := 12845
  basis := "依 §301.7432-1(f)、(g) 核对书面行政索赔的送达、内容、附件和签名，包括代表授权。完整行政索赔即构成未解除留置权的通知。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7432", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-7432-1.pdf"]
  lemma := "TaxLaw.ReviewFederal.unavailable_copy_and_authority"
  rule := TaxLaw.ReviewFederal.lienNotice

def «US:7433#4.0» : Site where
  address := ⟨"US:7433", 4, 0⟩
  digest := "82cff18e2422ee02e5e780d28b5dfa5448c0e15c3a65ce60b916730d3846d8b6"
  locator := "US:7433/c"
  words := "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code."
  message := "31 USC §1304"
  sample := "credits-us-7433"
  replay := 12846
  basis := "按条文指定的判决基金核对终局金钱判决、裁给或授权和解，查有无其他拨款及财政部核准，合计本金与法定利息、费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7433", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund false

def «US:7434#10.0» : Site where
  address := ⟨"US:7434", 10, 0⟩
  digest := "e2c1f91a14d3295772e4abb02b4e76743e686ddc081bf4b247af6634bd97a067"
  locator := "US:7434/f"
  words := "For purposes of this section, the term “information return” means any statement described in section 6724(d)(1)(A)."
  message := "§6724(d)(1)(A)"
  sample := "credits-us-7434"
  replay := 12847
  basis := "须是列明对他人付款数额、且由 §6724(d)(1)(A) 九项所列条款要求的申报。以具体款项编号核验。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7434", "https://www.govinfo.gov/link/uscode/26/6724"]
  lemma := "TaxLaw.ReviewFederal.payment_statement_narrower_than_all_returns"
  rule := TaxLaw.ReviewFederal.informationStatement

def «US:7435#5.0» : Site where
  address := ⟨"US:7435", 5, 0⟩
  digest := "029295f7e166d250285a744240865f612fd4be293c32940358fe2b6694eb67ee"
  locator := "US:7435/c"
  words := "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code."
  message := "31 USC §1304"
  sample := "credits-us-7435"
  replay := 12848
  basis := "按条文指定的判决基金核对终局金钱判决、裁给或授权和解，查有无其他拨款及财政部核准，合计本金与法定利息、费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7435", "https://www.govinfo.gov/link/uscode/31/1304", "https://www.govinfo.gov/link/uscode/28/2414", "https://www.irs.gov/pub/irs-ccdm/cc-2026-001.pdf"]
  lemma := "TaxLaw.ReviewFederal.alternative_appropriation_precludes_payment"
  rule := TaxLaw.ReviewFederal.judgmentFund false

def «US:7436#9.0» : Site where
  address := ⟨"US:7436", 9, 0⟩
  digest := "cc08c23c9f4a93d0aa356981d40dc8c890adb199ac49bd8da71fad1646d279f1"
  locator := "US:7436/c/3"
  words := "Rules similar to the rules of the last sentence of subsection (a), and subsections (c), (d), and (e), of section 7463 shall apply to proceedings conducted under this subsection."
  message := "§7463"
  sample := "credits-us-7436"
  replay := 12854
  basis := "按季计入适用的附加税或溢缴，核对 5 万美元、选举、庭前同意和终局前中止。简述理由、争议范围、复查与先例限制随程序变动。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7436", "https://www.govinfo.gov/link/uscode/26/7463", "https://www.govinfo.gov/link/uscode/26/7459", "https://www.govinfo.gov/link/uscode/26/7460"]
  lemma := "TaxLaw.ReviewFederal.each_quarter_includes_additions"
  rule := TaxLaw.ReviewFederal.smallWorkerCases

def «US:7436#10.0» : Site where
  address := ⟨"US:7436", 10, 0⟩
  digest := "cc08c23c9f4a93d0aa356981d40dc8c890adb199ac49bd8da71fad1646d279f1"
  locator := "US:7436/d/1"
  words := "The principles of subsections (a), (b), (c), (d), and (f) of section 6213, section 6214(a), section 6215, section 6503(a), section 6512, and section 7481 shall apply to proceedings brought under this section in the same manner as if the Secretary’s determination described in subsection (a) were a notice of deficiency."
  message := "Apply deficiency procedure principles"
  sample := "credits-us-7436"
  replay := 12854
  basis := "一般通知程序依 IRS Rev. Proc. 2022-13 计算国内 90 日、境外 150 日、破产禁诉期、假日和通知载明日。核对书面放弃、终局重定税额、追征时效中止加 60 日。§6213(b) 特例、§6512 退税另指向适用条文。Belagio 案允许衡平中止，法院在脚注 5 保留了 150 日是否适用的判断。依赖境外期间或逾期救济的案件另查法院裁定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7436", "https://www.govinfo.gov/link/uscode/26/6213", "https://www.govinfo.gov/link/uscode/26/6214", "https://www.govinfo.gov/link/uscode/26/6215", "https://www.govinfo.gov/link/uscode/26/6503", "https://www.govinfo.gov/link/uscode/26/6512", "https://www.govinfo.gov/link/uscode/26/7481", "https://www.irs.gov/irb/2022-06_IRB", "https://ustaxcourt.gov/files/documents/164_TC_163-174.pdf", "https://www.irs.gov/pub/irs-drop/rp-22-13.pdf"]
  lemma := "TaxLaw.ReviewFederal.abroad_and_bankruptcy_extend_notice"
  rule := TaxLaw.ReviewFederal.employmentDeficiency

def «US:7436#11.0» : Site where
  address := ⟨"US:7436", 11, 0⟩
  digest := "cc08c23c9f4a93d0aa356981d40dc8c890adb199ac49bd8da71fad1646d279f1"
  locator := "US:7436/d/2"
  words := "Section 7430 shall apply to proceedings brought under this section."
  message := "§7430"
  sample := "credits-us-7436"
  replay := 12854
  basis := "把独立核算的 §2412 净资产和人数限制接入 §7430 原 2025 算法，按胜诉或合格要约、行政程序和诉讼费用计算上限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7436", "https://www.govinfo.gov/link/uscode/26/7430", "https://www.govinfo.gov/link/uscode/28/2412", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-7430-5.pdf"]
  lemma := "TaxLaw.ReviewFederal.excessive_staff_blocks_worker_fees"
  rule := TaxLaw.ReviewFederal.employmentFees

def «US:7436#12.0» : Site where
  address := ⟨"US:7436", 12, 0⟩
  digest := "cc08c23c9f4a93d0aa356981d40dc8c890adb199ac49bd8da71fad1646d279f1"
  locator := "US:7436/e"
  words := "The term “employment tax” means any tax imposed by subtitle C."
  message := "Subtitle C"
  sample := "credits-us-7436"
  replay := 12854
  basis := "按开征税款的章核对副标题 C 的第 21 至 25 章，区分第 2 章自雇税。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7436", "https://www.govinfo.gov/link/uscode/26/3101", "https://www.govinfo.gov/link/uscode/26/3201", "https://www.govinfo.gov/link/uscode/26/3301", "https://www.govinfo.gov/link/uscode/26/3402", "https://www.govinfo.gov/link/uscode/26/3501"]
  lemma := "TaxLaw.ReviewFederal.self_employment_outside_subtitle_c"
  rule := TaxLaw.ReviewFederal.employmentTaxScope

def «US:7437#0.0» : Site where
  address := ⟨"US:7437", 0, 0⟩
  digest := "d896102f8fb0233287babd8589d9fb2ed88700b29462a84158261a2e2572c7a7"
  locator := "US:7437/1"
  words := "For determination of amount of any tax, additions to tax, etc., in title 11 cases, see section 505 of title 11 of the United States Code."
  message := "505 of title 11 of the United States Code"
  sample := "credits-us-7437"
  replay := 12843
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。11 USC 505 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7437", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/11/505"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["11 USC 505"]

def «US:7443#3.0» : Site where
  address := ⟨"US:7443", 3, 0⟩
  digest := "5693ad3122dc27a1bf46fe9b8257fddd7a0c9b970946ff0233cb38f0b57ba39c"
  locator := "US:7443/c/2"
  words := "For rate of salary and frequency of installment see section 135, title 28, United States Code, and section 5505, title 5, United States Code."
  message := "28 USC §135 and 5 USC §5505"
  sample := "credits-us-7443"
  replay := 12878
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。28 USC 135、5 USC 5505 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7443", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/28/135", "https://www.govinfo.gov/link/uscode/5/5505"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["28 USC 135", "5 USC 5505"]

def «US:7447#21.0» : Site where
  address := ⟨"US:7447", 21, 0⟩
  digest := "991a5b992596b89b9dfe5f14e01685c3046eea99ef924983d690fcecbfef1205"
  locator := "US:7447/e/2"
  words := "once made, shall be irrevocable;"
  message := "Irrevocable except subsection (i)"
  sample := "credits-us-7447"
  replay := 12880
  basis := "原退休金选举有 §7447(i) 的明确例外。书面撤销须在退休金或替代报酬初次起算前向 OPM 提交。认定可撤销后列出通知、撤销两项选举和返还带息余额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7447"]
  lemma := "TaxLaw.ReviewFederal.first_accrual_day_too_late"
  rule := TaxLaw.ReviewFederal.pensionElection

def «US:7447#42.0» : Site where
  address := ⟨"US:7447", 42, 0⟩
  digest := "991a5b992596b89b9dfe5f14e01685c3046eea99ef924983d690fcecbfef1205"
  locator := "US:7447/g/2/C"
  words := "such individual shall be paid the lump-sum credit computed under sections 8331(8) and 8401(19) of title 5 of the United States Code upon making application therefor with the Office of Personnel Management."
  message := "Lump-sum credit upon OPM application"
  sample := "credits-us-7447"
  replay := 12880
  basis := "选举有效且向 OPM 申请后，逐笔汇总 CSRS 或 FERS 未返还扣款和法定缴款。输入计息期内整月及 FERS 财政部基金年收益率，适用一年及以下排除、CSRS 历史截止或不足五年离职条件。分数单位为美分。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7447", "https://www.govinfo.gov/link/uscode/5/8331", "https://www.govinfo.gov/link/uscode/5/8401"]
  lemma := "TaxLaw.ReviewFederal.separate_csrs_and_fers_interest"
  rule := TaxLaw.ReviewFederal.civilLumpSum

def «US:7447A#22.0» : Site where
  address := ⟨"US:7447A", 22, 0⟩
  digest := "02c1fa4119cc57e9812d512b547cb931abfbcbb56b7eab7bdf8a1f61d83ac873"
  locator := "US:7447A/f"
  words := "The rules of subsections (f), (g), (h)(2), (i), and (j), and the first sentence of subsection (h)(1), of section 7447 shall apply to a special trial judge in the same manner as a judge of the Tax Court. For purposes of the preceding sentence, any reference to the President in such subsections shall be applied as if it were a reference to the chief judge."
  message := "Incorporated §7447 rules. Chief judge instead of President."
  sample := "credits-us-7447a"
  replay := 12882
  basis := "特别审判法官向首席法官提交书面残疾证明。非自愿退休须另有履职能力和增补法官必要性两项认定。有关退休金、撤销和储蓄计划复用法官年度核算。工资停止计提次日起，伤残退休的已选待遇按实际服务满十年取全薪，不满十年取半薪。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7447A", "https://www.govinfo.gov/link/uscode/26/7447"]
  lemma := "TaxLaw.ReviewFederal.disability_rate_at_ten_years"
  rule := TaxLaw.ReviewFederal.specialRetirement

def «US:7448#22.1» : Site where
  address := ⟨"US:7448", 22, 1⟩
  digest := "756d179a41a8ce17bd83c2edfa9b35723d6fbca93318f446e7ce66a8c822358b"
  locator := "US:7448/d"
  words := "Each judge or special trial judge electing under subsection (b) shall deposit, with interest at 3 percent per annum, compounded on December 31 of each year, to the credit of the survivors annuity fund, a sum equal to 3.5 percent of his judge’s or special trial judge’s salary and of his basic salary, pay, or compensation for service as a Senator, Representative, Delegate, or Resident Commissioner in Congress, and for any other civilian service within the purview of sections 8332 and 8411 of title 5 of the United States Code. Each such judge or special trial judge may elect to make such deposits in installments during the continuance of his service as a judge or special trial judge in such amount and under such conditions as may be determined in each instance by the chief judge. Notwithstanding the failure of a judge or special trial judge to make such deposit, credit shall be allowed for the service rendered, but the annuity of the surviving spouse of such judge or special trial judge shall be reduced by an amount equal to 10 percent of the amount of such deposit, computed as of the date of the death of such judge or special trial judge, unless such surviving spouse shall elect to eliminate such service entirely from credit under subsection (n), except that no deposit shall be required from a judge or special trial judge for any year with respect to which deductions from his salary were actually made under the civil service retirement laws and no deposit shall be required for any honorable service in the Army, Navy, Air Force, Marine Corps, or Coast Guard of the United States."
  message := "3% annual December compounding, mandatory-service exclusions"
  sample := "credits-us-7448"
  replay := 12883
  basis := "按未缴批次和计息年段计算工资 3.5% 及每年 12 月 31 日复利 3%，保留精确分数美分。跳过实扣公务员退休金或荣誉服役期间。死亡时沿用年资者扣欠款 10%，配偶可选剔除欠缴年资。首尾不足年比例由记录提供。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7448", "https://www.govinfo.gov/link/uscode/5/8332", "https://www.govinfo.gov/link/uscode/5/8411"]
  lemma := "TaxLaw.ReviewFederal.annual_compounding_and_civil_deductions"
  rule := TaxLaw.ReviewFederal.survivorDeposits

def «US:7448#23.0» : Site where
  address := ⟨"US:7448", 23, 0⟩
  digest := "756d179a41a8ce17bd83c2edfa9b35723d6fbca93318f446e7ce66a8c822358b"
  locator := "US:7448/e"
  words := "The Secretary of the Treasury shall invest from time to time, in interest-bearing securities of the United States or Federal farm loan bonds, such portions of the survivors annuity fund as in his judgment may not be immediately required for the payment of the annuities, refunds, and allowances as provided in this section. The income derived from such investments shall constitute a part of said fund for the purpose of paying annuities and of carrying out the provisions of subsections (g), (h), and (j)."
  message := "Treasury obligations and reinvestment"
  sample := "credits-us-7448"
  replay := 12883
  basis := "财政部按即时需要确定基金剩余金额，核对联邦付息证券或联邦农业贷款债券及金额，投资收益归回基金。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7448"]
  lemma := "TaxLaw.ReviewFederal.funding_limits"
  rule := TaxLaw.ReviewFederal.survivorFund false

def «US:7448#45.0» : Site where
  address := ⟨"US:7448", 45, 0⟩
  digest := "756d179a41a8ce17bd83c2edfa9b35723d6fbca93318f446e7ce66a8c822358b"
  locator := "US:7448/i/1"
  words := "Questions of dependency and disability arising under this section shall be determined by the chief judge subject to review only by the Tax Court, the decision of which shall be final and conclusive. The chief judge may order or direct at any time such medical or other examinations as he shall deem necessary to determine the facts relative to the nature and degree of disability of any dependent child who is an annuitant or applicant for annuity under this section, and may suspend or deny any such annuity for failure to submit to any examination so ordered or directed."
  message := "Chief judge dependency and disability findings"
  sample := "credits-us-7448"
  replay := 12883
  basis := "核对首席法官对受扶养子女申请人或领取人命令必要检查、未遵命时暂停或拒绝的权限。只有税务法院可终局复查。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7448"]
  lemma := "TaxLaw.ReviewFederal.exam_order_required"
  rule := TaxLaw.ReviewFederal.examinationAuthority

def «US:7448#77.0» : Site where
  address := ⟨"US:7448", 77, 0⟩
  digest := "756d179a41a8ce17bd83c2edfa9b35723d6fbca93318f446e7ce66a8c822358b"
  locator := "US:7448/o"
  words := "Nothing contained in this section shall be construed to prevent a surviving spouse eligible therefor from simultaneously receiving an annuity under this section and any annuity to which such spouse would otherwise be entitled under any other law without regard to this section, but in computing such other annuity service used in the computation of such spouse’s annuity under this section shall not be credited."
  message := "Other annuity may coexist without double service credit"
  sample := "credits-us-7448"
  replay := 12883
  basis := "复用原遗属资格和年度抚恤金。可同时领取另法年金，后者可计的服务期按唯一期间编号剔除重叠。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7448"]
  lemma := "TaxLaw.ReviewFederal.other_annuity_excludes_duplicate_periods"
  rule := TaxLaw.ReviewFederal.concurrentAnnuities

def «US:7448#82.0» : Site where
  address := ⟨"US:7448", 82, 0⟩
  digest := "756d179a41a8ce17bd83c2edfa9b35723d6fbca93318f446e7ce66a8c822358b"
  locator := "US:7448/t"
  words := "Funds necessary to carry out the provisions of this section may be appropriated out of any money in the Treasury not otherwise appropriated."
  message := "Appropriation authority"
  sample := "credits-us-7448"
  replay := 12883
  basis := "核对所需额及国库未另作拨款金额，计算可拨资金上限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7448"]
  lemma := "TaxLaw.ReviewFederal.funding_limits"
  rule := TaxLaw.ReviewFederal.survivorFund true

def «US:7456#8.0» : Site where
  address := ⟨"US:7456", 8, 0⟩
  digest := "261e4d4f221e1b97465969766104736eb52cff10f885e28f93d6e113d3448e97"
  locator := "US:7456/c"
  words := "It shall have such assistance in the carrying out of its lawful writ, process, order, rule, decree, or command as is available to a court of the United States. The United States marshal for any district in which the Tax Court is sitting shall, when requested by the chief judge of the Tax Court, attend any session of the Tax Court in such district and may otherwise provide, when requested by the chief judge of the Tax Court, for the security of the Tax Court, including the personal protection of Tax Court judges, court officers, witnesses, and other threatened persons in the interests of justice, where criminal intimidation impedes on the functioning of the judicial process or any other official proceeding. The United States Marshals Service retains final authority regarding security requirements for the Tax Court."
  message := "Access to enforcement assistance"
  sample := "credits-us-7456"
  replay := 12862
  basis := "区分依法执行获协助、首席法官请求驻区联邦法警出席开庭的义务和威胁阻碍程序时的安保权限。最终决定权属联邦法警局。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7456"]
  lemma := "TaxLaw.ReviewFederal.attendance_independent_of_intimidation"
  rule := TaxLaw.ReviewFederal.courtAssistance

def «US:7459#6.0» : Site where
  address := ⟨"US:7459", 6, 0⟩
  digest := "e1f8a0d098769b0923779aafa1e885f2ba3682b7e68f8e3701393936fc03695c"
  locator := "US:7459/g"
  words := "For penalty for taxpayer instituting proceedings before Tax Court merely for delay, see section 6673."
  message := "§6673"
  sample := "credits-us-7459"
  replay := 12864
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6673 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7459", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6673"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6673"]

def «US:7465#0.0» : Site where
  address := ⟨"US:7465", 0, 0⟩
  digest := "4062ad971df6f22971a37ea8a438ae7942f7b65fec6b13454c6c37c1e8d97eb0"
  locator := "US:7465/1"
  words := "For rules of burden of proof in transferee proceedings, see section 6902(a)."
  message := "6902(a)"
  sample := "credits-us-7465"
  replay := 12868
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6902/a 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7465", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6902"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6902/a"]

def «US:7466#0.0» : Site where
  address := ⟨"US:7466", 0, 0⟩
  digest := "420eaa669f71a3366d44c06508fba1da50fda9c5d3d5af8afd20a4a0defdb8e4"
  locator := "US:7466/a"
  words := "The Tax Court shall prescribe rules, consistent with the provisions of chapter 16 of title 28, United States Code, establishing procedures for the filing of complaints with respect to the conduct of any judge or special trial judge of the Tax Court and for the investigation and resolution of such complaints. In investigating and taking action with respect to any such complaint, the Tax Court shall have the powers granted to a judicial council under such chapter."
  message := "Judicial council powers and procedures"
  sample := "credits-us-7466"
  replay := 12869
  basis := "核对税务法院投诉与司法委员会权限，分别判定可移送、须认证、可请复议及司法会议转总统的条件。总统罢免税务法院法官以 §7443(f) 法定理由、通知和公开听证机会为限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7466", "https://www.govinfo.gov/link/uscode/26/7443", "https://www.govinfo.gov/link/uscode/26/7443A", "https://www.govinfo.gov/link/uscode/28/354", "https://www.govinfo.gov/link/uscode/28/355", "https://www.govinfo.gov/link/uscode/28/357", "https://www.govinfo.gov/link/uscode/28/360"]
  lemma := "TaxLaw.ReviewFederal.referral_precedes_removal"
  rule := TaxLaw.ReviewFederal.judgeComplaints

def «US:7466#1.0» : Site where
  address := ⟨"US:7466", 1, 0⟩
  digest := "420eaa669f71a3366d44c06508fba1da50fda9c5d3d5af8afd20a4a0defdb8e4"
  locator := "US:7466/b"
  words := "The provisions of sections 354(b) through 360 of title 28, United States Code, regarding referral or certification to, and petition for review in the Judicial Conference of the United States, and action thereon, shall apply to the exercise by the Tax Court of the powers of a judicial council under subsection (a). The determination pursuant to section 354(b) or 355 of title 28, United States Code, shall be made based on the grounds for removal of a judge from office under section 7443(f), and certification and transmittal by the Conference of any complaint shall be made to the President for consideration under section 7443(f)."
  message := "§7443(f) and 28 USC §§354–360"
  sample := "credits-us-7466"
  replay := 12869
  basis := "核对税务法院投诉与司法委员会权限，分别判定可移送、须认证、可请复议及司法会议转总统的条件。总统罢免税务法院法官以 §7443(f) 法定理由、通知和公开听证机会为限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7466", "https://www.govinfo.gov/link/uscode/26/7443", "https://www.govinfo.gov/link/uscode/26/7443A", "https://www.govinfo.gov/link/uscode/28/354", "https://www.govinfo.gov/link/uscode/28/355", "https://www.govinfo.gov/link/uscode/28/357", "https://www.govinfo.gov/link/uscode/28/360"]
  lemma := "TaxLaw.ReviewFederal.referral_precedes_removal"
  rule := TaxLaw.ReviewFederal.judgeComplaints

def «US:7471#4.0» : Site where
  address := ⟨"US:7471", 4, 0⟩
  digest := "770030dfbcbf75e598d6aca4773c4b52c7a14cadbfea0bce4c79a3d4c8f888ab"
  locator := "US:7471/a/4"
  words := "The Tax Court may fix and adjust the compensation for the clerk and other employees of the Tax Court without regard to the provisions of chapter 51, subchapter III of chapter 53, or section 5373 of title 5 , United States Code. To the maximum extent feasible, the Tax Court shall compensate employees at rates consistent with those for employees holding comparable positions in courts established under Article III of the Constitution of the United States."
  message := "Comparable Article III compensation when feasible"
  sample := "credits-us-7471"
  replay := 12870
  basis := "核对法院定薪权限、可比第三条法院职位的可行年薪区间及拟付薪资。区间未知时保留尽可能比照的义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7471", "https://www.govinfo.gov/link/uscode/5/5373"]
  lemma := "TaxLaw.ReviewFederal.salary_above_comparable_range"
  rule := TaxLaw.ReviewFederal.courtSalary

def «US:7471#18.0» : Site where
  address := ⟨"US:7471", 18, 0⟩
  digest := "770030dfbcbf75e598d6aca4773c4b52c7a14cadbfea0bce4c79a3d4c8f888ab"
  locator := "US:7471/a/10"
  words := "Any personnel management system of the Tax Court shall—"
  message := "5 USC §§2301(b), 2302(b)"
  sample := "credits-us-7471"
  replay := 12870
  basis := "以法院人事制度实际纳入的款号逐项核对九条功绩原则、十四类禁止行为和行政机关优待资格，列出缺漏的条款。个案是否违法须按具体条款另判。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7471", "https://www.govinfo.gov/link/uscode/5/2301", "https://www.govinfo.gov/link/uscode/5/2302"]
  lemma := "TaxLaw.ReviewFederal.duplicate_prohibition_does_not_supply_omitted_one"
  rule := TaxLaw.ReviewFederal.courtPolicy

def «US:7471#19.0» : Site where
  address := ⟨"US:7471", 19, 0⟩
  digest := "770030dfbcbf75e598d6aca4773c4b52c7a14cadbfea0bce4c79a3d4c8f888ab"
  locator := "US:7471/a/10/A"
  words := "include the principles set forth in section 2301(b) of title 5 , United States Code;"
  message := "5 USC §§2301(b), 2302(b)"
  sample := "credits-us-7471"
  replay := 12870
  basis := "以法院人事制度实际纳入的款号逐项核对九条功绩原则、十四类禁止行为和行政机关优待资格，列出缺漏的条款。个案是否违法须按具体条款另判。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7471", "https://www.govinfo.gov/link/uscode/5/2301", "https://www.govinfo.gov/link/uscode/5/2302"]
  lemma := "TaxLaw.ReviewFederal.duplicate_prohibition_does_not_supply_omitted_one"
  rule := TaxLaw.ReviewFederal.courtPolicy

def «US:7471#20.0» : Site where
  address := ⟨"US:7471", 20, 0⟩
  digest := "770030dfbcbf75e598d6aca4773c4b52c7a14cadbfea0bce4c79a3d4c8f888ab"
  locator := "US:7471/a/10/B"
  words := "prohibit personnel practices prohibited under section 2302(b) of title 5 , United States Code; and"
  message := "5 USC §§2301(b), 2302(b)"
  sample := "credits-us-7471"
  replay := 12870
  basis := "以法院人事制度实际纳入的款号逐项核对九条功绩原则、十四类禁止行为和行政机关优待资格，列出缺漏的条款。个案是否违法须按具体条款另判。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7471", "https://www.govinfo.gov/link/uscode/5/2301", "https://www.govinfo.gov/link/uscode/5/2302"]
  lemma := "TaxLaw.ReviewFederal.duplicate_prohibition_does_not_supply_omitted_one"
  rule := TaxLaw.ReviewFederal.courtPolicy

def «US:7476#14.0» : Site where
  address := ⟨"US:7476", 14, 0⟩
  digest := "5fa7263453879fa1541900c0c7b99e3f3af448f074c3c3e93a3be97b8c3944d8"
  locator := "US:7476/d"
  words := "For provisions concerning intervention by Pension Benefit Guaranty Corporation and Secretary of Labor in actions brought under this section and right of Pension Benefit Guaranty Corporation to bring action, see section 3001(c) of subtitle A of title III of the Employee Retirement Income Security Act of 1974."
  message := "PBGC intervention"
  sample := "credits-us-7476"
  replay := 12855
  basis := "所引 ERISA §3001(c) 编为 29 USC §1201(c)。PBGC 可介入或起诉，劳工部长的介入以指定员工组申请为条件。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7476", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/29/1201"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["29 USC 1201(c)"]

def «US:7481#15.0» : Site where
  address := ⟨"US:7481", 15, 0⟩
  digest := "18668ef08fa4e30e929e100b23245adca29460363e1d2f86d34ff8e6b338fced"
  locator := "US:7481/a/5"
  words := "As used in this section, the term “mandate”, in case a mandate has been recalled prior to the expiration of 30 days from the date of issuance thereof, means the final mandate."
  message := "Final mandate if recalled within 30 days"
  sample := "credits-us-7481"
  replay := 12874
  basis := "按发令、撤回和最终令日期判定 §7481 的 mandate。日粒度将第三十日届满前的撤回计在内。及时撤回而最终令日期缺失时标出缺项。最高法院维持原判时接回现有终局算法。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7481"]
  lemma := "TaxLaw.ReviewFederal.early_and_late_recall"
  rule := TaxLaw.ReviewFederal.finalMandate

def «US:7482#19.0» : Site where
  address := ⟨"US:7482", 19, 0⟩
  digest := "b022c6db9fec4a189c5e29171e20d9150b8c4805c52f2fa3c52a1330c991ae86"
  locator := "US:7482/c/2"
  words := "Rules for review of decisions of the Tax Court shall be those prescribed by the Supreme Court under section 2072 of title 28 of the United States Code."
  message := "Appellate rules and bonds for costs"
  sample := "credits-us-7482"
  replay := 12875
  basis := "按 28 USC §2072 及 FRAP 13、14 核对适用于税务法院上诉的整数规则编号，含第 35 条并入第 40 条。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7482", "https://www.govinfo.gov/link/uscode/28/2072", "https://www.uscourts.gov/sites/default/files/2025-02/federal-rules-of-appellate-procedure-dec-1-2024_0.pdf"]
  lemma := "TaxLaw.ReviewFederal.tax_appeal_timing_rule"
  rule := TaxLaw.ReviewFederal.taxAppealRules

def «US:7482#20.0» : Site where
  address := ⟨"US:7482", 20, 0⟩
  digest := "b022c6db9fec4a189c5e29171e20d9150b8c4805c52f2fa3c52a1330c991ae86"
  locator := "US:7482/c/3"
  words := "Nothing in section 7483 shall be construed as relieving the petitioner from making or filing such undertakings as the court may require as a condition of or in connection with the review."
  message := "Appellate rules and bonds for costs"
  sample := "credits-us-7482"
  replay := 12875
  basis := "核对法院要求的担保或承诺是否已履行，按维持原判及拖延、轻率或欠缺根据的认定判断是否有判罚权限。§7482(c)(4) 法律效果是向美国支付罚款。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7482", "https://www.govinfo.gov/link/uscode/26/7483"]
  lemma := "TaxLaw.ReviewFederal.sanction_requires_affirmance"
  rule := TaxLaw.ReviewFederal.appealConditions

def «US:7482#21.0» : Site where
  address := ⟨"US:7482", 21, 0⟩
  digest := "b022c6db9fec4a189c5e29171e20d9150b8c4805c52f2fa3c52a1330c991ae86"
  locator := "US:7482/c/4"
  words := "The United States Court of Appeals and the Supreme Court shall have the power to require the taxpayer to pay to the United States a penalty in any case where the decision of the Tax Court is affirmed and it appears that the appeal was instituted or maintained primarily for delay or that the taxpayer’s position in the appeal is frivolous or groundless."
  message := "Additional security may be required"
  sample := "credits-us-7482"
  replay := 12875
  basis := "核对法院要求的担保或承诺是否已履行，按维持原判及拖延、轻率或欠缺根据的认定判断是否有判罚权限。§7482(c)(4) 法律效果是向美国支付罚款。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7482", "https://www.govinfo.gov/link/uscode/26/7483"]
  lemma := "TaxLaw.ReviewFederal.sanction_requires_affirmance"
  rule := TaxLaw.ReviewFederal.appealConditions

def «US:7485#5.0» : Site where
  address := ⟨"US:7485", 5, 0⟩
  digest := "c5213682afd7d5b48eab4e1f580b1ceed8c7f05d19e8e43fd583aab155d4aef7"
  locator := "US:7485/c/1"
  words := "For requirement of additional security notwithstanding this section, see section 7482(c)(3)."
  message := "7482(c)(3)"
  sample := "credits-us-7485"
  replay := 12876
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7482/c/3 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7485", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7482"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7482/c/3"]

def «US:7485#6.0» : Site where
  address := ⟨"US:7485", 6, 0⟩
  digest := "c5213682afd7d5b48eab4e1f580b1ceed8c7f05d19e8e43fd583aab155d4aef7"
  locator := "US:7485/c/2"
  words := "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."
  message := "9303 of title 31 , United States Code"
  sample := "credits-us-7485"
  replay := 12876
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。31 USC 9303 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7485", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/31/9303"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["31 USC 9303"]

def «US:7487#1.0» : Site where
  address := ⟨"US:7487", 1, 0⟩
  digest := "17539bfa56c26a4ae52303bed8803d7b0b29163ec5b3c14fc94ba6915f180066"
  locator := "US:7487/2"
  words := "For authority of the Tax Court to fix fees for transcript of records, see section 7474."
  message := "§7474"
  sample := "credits-us-7487"
  replay := 12877
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7474 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7487", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7474"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7474"]

def «US:7501#1.0» : Site where
  address := ⟨"US:7501", 1, 0⟩
  digest := "4f11b55a794dbd04b3c4b7e2fc1d7d63ee488d2dbf7d4cc22f38e79a057c4667"
  locator := "US:7501/b"
  words := "For penalties applicable to violations of this section, see sections 6672 and 7202."
  message := "§§6672, 7202"
  sample := "credits-us-7501"
  replay := 12884
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6672、US:7202 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7501", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6672", "https://www.govinfo.gov/link/uscode/26/7202"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6672", "US:7202"]

def «US:7518#80.0» : Site where
  address := ⟨"US:7518", 80, 0⟩
  digest := "f28da7a802c1989621c1e6916fd0c0727275515f31dbf406e44a6ac663da4390"
  locator := "US:7518/g/6/C"
  words := "Any nonqualified withdrawal excluded from gross income under subparagraph (A) shall be excluded in determining taxable income under section 172(b)(2)."
  message := "§172(b)(2)"
  sample := "credits-us-7518"
  replay := 12896
  basis := "按原基金分账算应剔除的非合格提款，分开处理从未带来税收利益的存入额。输入 2025 年 §172(b)(2)(A) 其他调整后的数，并计算排除提款、20% 调整及零下限后尚可结转的损失。两项调整前基数含实际及视同提款。§7518(f)(5) 未按规定返存的处置收益以先前调减成本额为限，按视同提款一并剔除。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7518", "https://www.govinfo.gov/link/uscode/26/172"]
  lemma := "TaxLaw.ReviewFederal.fleet_exclusion_preserves_carry"
  rule := TaxLaw.ReviewFederal.carryFleet

def «US:7518#84.0» : Site where
  address := ⟨"US:7518", 84, 0⟩
  digest := "f28da7a802c1989621c1e6916fd0c0727275515f31dbf406e44a6ac663da4390"
  locator := "US:7518/i"
  words := "For purposes of this section, any term defined in chapter 535 of title 46, United States Code, which is also used in this section (including the definition of “Secretary”) shall have the meaning given such term by such chapter as in effect on the date of the enactment of this section."
  message := "46 USC chapter 535"
  sample := "credits-us-7518"
  replay := 12896
  basis := "§7518(i) 按制定日 1986-10-22 取义。依前身 Merchant Marine Act §607(k)、小型渔船特例和法典重编表，计算合格、协定船舶和主管部长。另列 2022 年后 §53501 对国内贸易的较宽定义。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7518", "https://www.govinfo.gov/link/uscode/46/53501", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/xhtml/CFR-2025-title26-vol16.html", "https://www.maritime.dot.gov/grants/capital-construction-fund"]
  lemma := "TaxLaw.ReviewFederal.later_expansion_of_qualified_domestic_trade"
  rule := TaxLaw.ReviewFederal.shipTerms

def «US:7519#48.0» : Site where
  address := ⟨"US:7519", 48, 0⟩
  digest := "a216d559b9273e9359be51908ae4eb32399d1c8b16e0a832757d0c46cab2e8ec"
  locator := "US:7519/f/4/B"
  words := "For purposes of part II of subchapter A of chapter 68, any payment required by this section shall be treated as a tax."
  message := "Chapter 68 assessable penalties"
  sample := "credits-us-7519"
  replay := 12897
  basis := "复用 2025 年 §444 选举和 §7519 应付款，将其作为第 68 章 A 分章第二部分的税计算 §6664(a) 少报基数。另列少缴金额，准确性或欺诈处罚仍需具体依据。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7519", "https://www.govinfo.gov/link/uscode/26/444", "https://www.govinfo.gov/link/uscode/26/6662", "https://www.govinfo.gov/link/uscode/26/6663", "https://www.govinfo.gov/link/uscode/26/6664"]
  lemma := "TaxLaw.ReviewFederal.late_and_understated_are_distinct"
  rule := TaxLaw.ReviewFederal.paymentAsTax

def «US:7526#18.0» : Site where
  address := ⟨"US:7526", 18, 0⟩
  digest := "91b5dd85098e9e295de7760e263ab6b424d5c06fd8c646fce5db5f99711dead3"
  locator := "US:7526/c/4/B"
  words := "the existence of other low-income taxpayer clinics serving the same population;"
  message := "Local coverage, quality and alternative funding"
  sample := "credits-us-7526"
  replay := 12899
  basis := "核验同人群诊所数量、管理员和代理人资历、有无服务记录，汇总其他拨款、捐款及主办机构资源。复用 §7526 配套资金上限，不自行指定因素权重或授款结果。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7526"]
  lemma := "TaxLaw.ReviewFederal.new_clinic_remains_eligible"
  rule := TaxLaw.ReviewFederal.clinicConsiderations

def «US:7526#19.0» : Site where
  address := ⟨"US:7526", 19, 0⟩
  digest := "91b5dd85098e9e295de7760e263ab6b424d5c06fd8c646fce5db5f99711dead3"
  locator := "US:7526/c/4/C"
  words := "the quality of the program offered by the low-income taxpayer clinic, including the qualifications of its administrators and qualified representatives, and its record, if any, in providing service to low-income taxpayers; and"
  message := "Local coverage, quality and alternative funding"
  sample := "credits-us-7526"
  replay := 12899
  basis := "核验同人群诊所数量、管理员和代理人资历、有无服务记录，汇总其他拨款、捐款及主办机构资源。复用 §7526 配套资金上限，不自行指定因素权重或授款结果。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7526"]
  lemma := "TaxLaw.ReviewFederal.new_clinic_remains_eligible"
  rule := TaxLaw.ReviewFederal.clinicConsiderations

def «US:7526#20.0» : Site where
  address := ⟨"US:7526", 20, 0⟩
  digest := "91b5dd85098e9e295de7760e263ab6b424d5c06fd8c646fce5db5f99711dead3"
  locator := "US:7526/c/4/D"
  words := "alternative funding sources available to the clinic, including amounts received from other grants and contributions, and the endowment and resources of the institution sponsoring the clinic."
  message := "Local coverage, quality and alternative funding"
  sample := "credits-us-7526"
  replay := 12899
  basis := "核验同人群诊所数量、管理员和代理人资历、有无服务记录，汇总其他拨款、捐款及主办机构资源。复用 §7526 配套资金上限，不自行指定因素权重或授款结果。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7526"]
  lemma := "TaxLaw.ReviewFederal.new_clinic_remains_eligible"
  rule := TaxLaw.ReviewFederal.clinicConsiderations

def «US:7527A#12.0» : Site where
  address := ⟨"US:7527A", 12, 0⟩
  digest := "2cbfc5d79b2383670e4030e94359b2dd943bcc9e4db4d033cd446d6ccc3ac7ea"
  locator := "US:7527A/b/4"
  words := "If information contained in the taxpayer’s return of tax for the reference taxable year does not establish the status of the taxpayer as being described in section 24(i)(1), the Secretary shall, for purposes of paragraph (1)(A), determine such status based on information known to the Secretary."
  message := "Available information for §24(i)(1) status"
  sample := "credits-us-7527a"
  replay := 13023
  basis := "限联邦 2021 年 7 至 12 月预付，依当时 §24(i)(1) 判断参考年度按 §32 计算的居所天数是否过半。联报一人满足即可，税表不能判定时才转用部长掌握的资料。§7527A(f) 剔除波多黎各居住替代条件。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7527A", "https://www.govinfo.gov/content/pkg/USCODE-2021-title26/html/USCODE-2021-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec24.htm", "https://www.govinfo.gov/link/uscode/26/32"]
  lemma := "TaxLaw.ReviewFederal.either_spouse_strict_half_and_return_priority"
  rule := TaxLaw.ReviewFederal.advanceEstimate

def «US:7527A#13.0» : Site where
  address := ⟨"US:7527A", 13, 0⟩
  digest := "2cbfc5d79b2383670e4030e94359b2dd943bcc9e4db4d033cd446d6ccc3ac7ea"
  locator := "US:7527A/b/5"
  words := "A child shall not be taken into account in determining the annual advance amount under paragraph (1) if the death of such child is known to the Secretary as of the beginning of the calendar year for which the estimate under such paragraph is made."
  message := "Omit deaths known at year's start"
  sample := "credits-us-7527a"
  replay := 13023
  basis := "按参考年度申报或更新名册、2021 年末年龄和年初已知死亡筛选，计算 3,000 或 3,600 美元、两段收入递减、预付一半及已付余额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7527A", "https://www.govinfo.gov/content/pkg/USCODE-2021-title26/html/USCODE-2021-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec24.htm"]
  lemma := "TaxLaw.ReviewFederal.death_age_and_magi"
  rule := TaxLaw.ReviewFederal.advanceEstimate

def «US:7527A#23.0» : Site where
  address := ⟨"US:7527A", 23, 0⟩
  digest := "2cbfc5d79b2383670e4030e94359b2dd943bcc9e4db4d033cd446d6ccc3ac7ea"
  locator := "US:7527A/e/2"
  words := "Rules similar to the rules of subparagraphs (B) and (C) of section 6428A(f)(3) shall apply for purposes of this section."
  message := "§6428A(f)(3)(B) and (C)"
  sample := "credits-us-7527a"
  replay := 13023
  basis := "适用 §6428A(f)(3)(B)、(C) 的账户条件及 2019 年起算日，核验付款官更正信息的权限。欺诈或鲁莽失职不受列举的责任豁免保护。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7527A", "https://www.govinfo.gov/link/uscode/26/6428A", "https://www.govinfo.gov/link/uscode/31/3325", "https://www.govinfo.gov/link/uscode/31/3332"]
  lemma := "TaxLaw.ReviewFederal.payee_ownership_and_fraud"
  rule := TaxLaw.ReviewFederal.advanceDelivery

def «US:7527A#37.0» : Site where
  address := ⟨"US:7527A", 37, 0⟩
  digest := "2cbfc5d79b2383670e4030e94359b2dd943bcc9e4db4d033cd446d6ccc3ac7ea"
  locator := "US:7527A/g"
  words := "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary or appropriate to carry out the purposes of this section and subsections (i)(1) and (j) of section 24, including regulations or other guidance which provides for the application of such provisions where the filing status of the taxpayer for a taxable year is different from the status used for determining the annual advance amount."
  message := "Implementing guidance"
  sample := "credits-us-7527a"
  replay := 13023
  basis := "保留发布身份变更指引的义务。使用 2021 年各申报人 IRS 记录已分配的预付款和 Schedule 8812 人数，按实际申报身份汇总并计算抵免、偿还保护递减及追加税。分数单位为美分。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7527A", "https://www.govinfo.gov/content/pkg/USCODE-2021-title26/html/USCODE-2021-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec24.htm", "https://www.irs.gov/pub/irs-prior/i1040s8--2021.pdf"]
  lemma := "TaxLaw.ReviewFederal.separate_filer_uses_own_advances_and_threshold"
  rule := TaxLaw.ReviewFederal.statusChange

def «US:7530#43.0» : Site where
  address := ⟨"US:7530", 43, 0⟩
  digest := "ff2aef229eea14dc9b5b780580a148a6231a4147a02b2af9912396aaf3d60ca2"
  locator := "US:7530/d"
  words := "For purposes of section 1324 of title 31 , United States Code, the payments under this section shall be treated in the same manner as a refund due from a credit provision referred to in subsection (b)(2) of such section."
  message := "31 USC §1324"
  sample := "credits-us-7530"
  replay := 13022
  basis := "复用属地年度 EITC 支持资金、宣传支出上限和报告条件，将可付金额按 31 USC §1324(b)(2) 的退税拨款对待。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7530", "https://www.govinfo.gov/link/uscode/31/1324"]
  lemma := "TaxLaw.ReviewFederal.island_disbursement_requires_reporting"
  rule := TaxLaw.ReviewFederal.islandRefunds

def «US:7601#1.0» : Site where
  address := ⟨"US:7601", 1, 0⟩
  digest := "d5df9dc8d80475f3be15de39c1743fc0f43d87ebab7fbd4506194b6c1421b1c7"
  locator := "US:7601/b"
  words := "For penalties applicable to forcible obstruction or hindrance of Treasury officers or employees in the performance of their duties, see section 7212."
  message := "§7212"
  sample := "credits-us-7601"
  replay := 13030
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7212 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7601", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7212"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7212"]

def «US:7604#2.0» : Site where
  address := ⟨"US:7604", 2, 0⟩
  digest := "499d032b350c3f2e6308791e5df87a32523bf487172ee05777fded0d2e860a8c"
  locator := "US:7604/c/1"
  words := "For authority of district courts generally to enforce the provisions of this title, see section 7402."
  message := "7402"
  sample := "credits-us-7604"
  replay := 13026
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7402 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7604", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7402"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7402"]

def «US:7604#3.0» : Site where
  address := ⟨"US:7604", 3, 0⟩
  digest := "499d032b350c3f2e6308791e5df87a32523bf487172ee05777fded0d2e860a8c"
  locator := "US:7604/c/2"
  words := "For penalties applicable to violation of section 6420(e)(2), 6421(g)(2), 6427(j)(2), or 7602, see section 7210."
  message := "7210"
  sample := "credits-us-7604"
  replay := 13026
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7210 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7604", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7210"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7210"]

def «US:7605#2.0» : Site where
  address := ⟨"US:7605", 2, 0⟩
  digest := "e7efd144e693dade3d7d17d6b71b402c459e491911444e4de044bd04ba434388"
  locator := "US:7605/c"
  words := "For provisions restricting church tax inquiries and examinations, see section 7611."
  message := "§7611"
  sample := "credits-us-7605"
  replay := 13027
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7611 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7605", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7611"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7611"]

def «US:7606#2.0» : Site where
  address := ⟨"US:7606", 2, 0⟩
  digest := "c8da1c6f93388f4a4b6952a5c3bf66b6d80d3e343ee07b29837598faa9eba04f"
  locator := "US:7606/c"
  words := "For penalty for refusal to permit entry or examination, see section 7342."
  message := "§7342"
  sample := "credits-us-7606"
  replay := 13031
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:7342 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7606", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/7342"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:7342"]

def «US:7608#5.0» : Site where
  address := ⟨"US:7608", 5, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/b/1"
  words := "Any criminal investigator of the Intelligence Division of the Internal Revenue Service whom the Secretary charges with the duty of enforcing any of the criminal provisions of the internal revenue laws, any other criminal provisions of law relating to internal revenue for the enforcement of which the Secretary is responsible, or any other law for which the Secretary has delegated investigatory authority to the Internal Revenue Service, is, in the performance of his duties, authorized to perform the functions described in paragraph (2)."
  message := "Verify appointment, jurisdiction and separate authority"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验调查人员身份、部长指派和履职状态，按联邦法律文书、税法违法事实和财产是否依法应没收分别判断本款权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.powers_limited_to_assigned_duty"
  rule := TaxLaw.ReviewFederal.investigatorAuthority

def «US:7608#6.0» : Site where
  address := ⟨"US:7608", 6, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/b/2"
  words := "The functions authorized under this subsection to be performed by an officer referred to in paragraph (1) are—"
  message := "Verify appointment, jurisdiction and separate authority"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验调查人员身份、部长指派和履职状态，按联邦法律文书、税法违法事实和财产是否依法应没收分别判断本款权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.powers_limited_to_assigned_duty"
  rule := TaxLaw.ReviewFederal.investigatorAuthority

def «US:7608#7.0» : Site where
  address := ⟨"US:7608", 7, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/b/2/A"
  words := "to execute and serve search warrants and arrest warrants, and serve subpoenas and summonses issued under authority of the United States;"
  message := "Verify appointment, jurisdiction and separate authority"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验调查人员身份、部长指派和履职状态，按联邦法律文书、税法违法事实和财产是否依法应没收分别判断本款权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.powers_limited_to_assigned_duty"
  rule := TaxLaw.ReviewFederal.investigatorAuthority

def «US:7608#8.0» : Site where
  address := ⟨"US:7608", 8, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/b/2/B"
  words := "to make arrests without warrant for any offense against the United States relating to the internal revenue laws committed in his presence, or for any felony cognizable under such laws if he has reasonable grounds to believe that the person to be arrested has committed or is committing any such felony; and"
  message := "Verify appointment, jurisdiction and separate authority"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验调查人员身份、部长指派和履职状态，按联邦法律文书、税法违法事实和财产是否依法应没收分别判断本款权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.powers_limited_to_assigned_duty"
  rule := TaxLaw.ReviewFederal.investigatorAuthority

def «US:7608#9.0» : Site where
  address := ⟨"US:7608", 9, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/b/2/C"
  words := "to make seizures of property subject to forfeiture under the internal revenue laws."
  message := "Verify appointment, jurisdiction and separate authority"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验调查人员身份、部长指派和履职状态，按联邦法律文书、税法违法事实和财产是否依法应没收分别判断本款权限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.powers_limited_to_assigned_duty"
  rule := TaxLaw.ReviewFederal.investigatorAuthority

def «US:7608#13.0» : Site where
  address := ⟨"US:7608", 13, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/1/A/i/I"
  words := "sections 1341 and 3324 of title 31, United States Code,"
  message := "Limited fiscal exception, only for the certified matter"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验 IRS 采购目的、权限、指定地点、拨款和局长或指定官员的书面必要性证明，再逐项标明五组可以豁免的财政采购规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/31/1341", "https://www.govinfo.gov/link/uscode/31/3324", "https://www.govinfo.gov/link/uscode/41/6301", "https://www.govinfo.gov/link/uscode/41/6306", "https://www.govinfo.gov/link/uscode/41/4501", "https://www.govinfo.gov/link/uscode/40/8141", "https://www.govinfo.gov/link/uscode/41/3901"]
  lemma := "TaxLaw.ReviewFederal.location_and_written_certification"
  rule := TaxLaw.ReviewFederal.purchaseException

def «US:7608#14.0» : Site where
  address := ⟨"US:7608", 14, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/1/A/i/II"
  words := "sections 6301(a) and (b)(1)–(3) and 6306 of title 41, United States Code,"
  message := "Limited fiscal exception, only for the certified matter"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验 IRS 采购目的、权限、指定地点、拨款和局长或指定官员的书面必要性证明，再逐项标明五组可以豁免的财政采购规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/31/1341", "https://www.govinfo.gov/link/uscode/31/3324", "https://www.govinfo.gov/link/uscode/41/6301", "https://www.govinfo.gov/link/uscode/41/6306", "https://www.govinfo.gov/link/uscode/41/4501", "https://www.govinfo.gov/link/uscode/40/8141", "https://www.govinfo.gov/link/uscode/41/3901"]
  lemma := "TaxLaw.ReviewFederal.location_and_written_certification"
  rule := TaxLaw.ReviewFederal.purchaseException

def «US:7608#15.0» : Site where
  address := ⟨"US:7608", 15, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/1/A/i/III"
  words := "chapter 45 of title 41, United States Code,"
  message := "Limited fiscal exception, only for the certified matter"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验 IRS 采购目的、权限、指定地点、拨款和局长或指定官员的书面必要性证明，再逐项标明五组可以豁免的财政采购规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/31/1341", "https://www.govinfo.gov/link/uscode/31/3324", "https://www.govinfo.gov/link/uscode/41/6301", "https://www.govinfo.gov/link/uscode/41/6306", "https://www.govinfo.gov/link/uscode/41/4501", "https://www.govinfo.gov/link/uscode/40/8141", "https://www.govinfo.gov/link/uscode/41/3901"]
  lemma := "TaxLaw.ReviewFederal.location_and_written_certification"
  rule := TaxLaw.ReviewFederal.purchaseException

def «US:7608#16.0» : Site where
  address := ⟨"US:7608", 16, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/1/A/i/IV"
  words := "section 8141 of title 40 , United States Code, and"
  message := "Limited fiscal exception, only for the certified matter"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验 IRS 采购目的、权限、指定地点、拨款和局长或指定官员的书面必要性证明，再逐项标明五组可以豁免的财政采购规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/31/1341", "https://www.govinfo.gov/link/uscode/31/3324", "https://www.govinfo.gov/link/uscode/41/6301", "https://www.govinfo.gov/link/uscode/41/6306", "https://www.govinfo.gov/link/uscode/41/4501", "https://www.govinfo.gov/link/uscode/40/8141", "https://www.govinfo.gov/link/uscode/41/3901"]
  lemma := "TaxLaw.ReviewFederal.location_and_written_certification"
  rule := TaxLaw.ReviewFederal.purchaseException

def «US:7608#17.0» : Site where
  address := ⟨"US:7608", 17, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/1/A/i/V"
  words := "section 3901 of title 41 , United States Code, and"
  message := "Limited fiscal exception, only for the certified matter"
  sample := "credits-us-7608"
  replay := 13032
  basis := "核验 IRS 采购目的、权限、指定地点、拨款和局长或指定官员的书面必要性证明，再逐项标明五组可以豁免的财政采购规定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/31/1341", "https://www.govinfo.gov/link/uscode/31/3324", "https://www.govinfo.gov/link/uscode/41/6301", "https://www.govinfo.gov/link/uscode/41/6306", "https://www.govinfo.gov/link/uscode/41/4501", "https://www.govinfo.gov/link/uscode/40/8141", "https://www.govinfo.gov/link/uscode/41/3901"]
  lemma := "TaxLaw.ReviewFederal.location_and_written_certification"
  rule := TaxLaw.ReviewFederal.purchaseException

def «US:7608#34.0» : Site where
  address := ⟨"US:7608", 34, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/4/B/iv/III"
  words := "a detailed description of the operation including the potential violation being investigated and whether the operation is being conducted under grand jury auspices, and"
  message := "Required agency report and audit findings"
  sample := "credits-us-7608"
  replay := 13032
  basis := "按年度末仍在办或年内已结束判定国会报告义务，结案取活动结束与非上诉刑事程序结束的较晚日。检查详细说明、潜在违法、大陪审团状态和诉讼结果。年度报告不受单项财务审计豁免范围限制。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.annual_report_reaches_nonexempt_operations"
  rule := TaxLaw.ReviewFederal.annualAgencyReport

def «US:7608#35.0» : Site where
  address := ⟨"US:7608", 35, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/4/B/iv/IV"
  words := "the results of the operation including the results of criminal proceedings."
  message := "Required agency report and audit findings"
  sample := "credits-us-7608"
  replay := 13032
  basis := "按年度末仍在办或年内已结束判定国会报告义务，结案取活动结束与非上诉刑事程序结束的较晚日。检查详细说明、潜在违法、大陪审团状态和诉讼结果。年度报告不受单项财务审计豁免范围限制。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608"]
  lemma := "TaxLaw.ReviewFederal.annual_report_reaches_nonexempt_operations"
  rule := TaxLaw.ReviewFederal.annualAgencyReport

def «US:7608#40.0» : Site where
  address := ⟨"US:7608", 40, 0⟩
  digest := "672571f1a5bed1c6cc243dffd5fefe48c19c63a7b8ca7653918bcb531548466b"
  locator := "US:7608/c/5/B"
  words := "The term “employees” has the meaning given such term by section 2105 of title 5 , United States Code."
  message := "Statutory personnel definition"
  sample := "credits-us-7608"
  replay := 13032
  basis := "取 5 USC §2105 的通常身份、法定委任人、公务及监督要件，并检查邮政、后备役身份和海军学院指定部门的 1996 年过渡规则。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7608", "https://www.govinfo.gov/link/uscode/5/2105"]
  lemma := "TaxLaw.ReviewFederal.effective_supervision_and_grandfathering"
  rule := TaxLaw.ReviewFederal.auditEmployee

def «US:7609#2.0» : Site where
  address := ⟨"US:7609", 2, 0⟩
  digest := "8e1beef55bb7ff6c205de42a64efaaaa401c827bfbf06f8336ca958123ef7ca3"
  locator := "US:7609/a/3"
  words := "Any summons to which this subsection applies (and any summons in aid of collection described in subsection (c)(2)(D)) shall identify the taxpayer to whom the summons relates or the other person to whom the records pertain and shall provide such other information as will enable the person summoned to locate the records required under the summons."
  message := "Identify records and relevant person"
  sample := "credits-us-7609"
  replay := 13028
  basis := "按传票依据、原通知例外和请求材料判断标识与检索信息义务。协助征收的例外仍须标识，账册、文件和其他数据均属记录。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7609", "https://www.govinfo.gov/link/uscode/26/7602", "https://www.govinfo.gov/link/uscode/26/7612"]
  lemma := "TaxLaw.ReviewFederal.collection_exception_preserves_identification"
  rule := TaxLaw.ReviewFederal.requiredIdentification

def «US:7609#18.0» : Site where
  address := ⟨"US:7609", 18, 0⟩
  digest := "8e1beef55bb7ff6c205de42a64efaaaa401c827bfbf06f8336ca958123ef7ca3"
  locator := "US:7609/c/4"
  words := "For purposes of this section, the term “records” includes books, papers, and other data."
  message := "All recorded materials"
  sample := "credits-us-7609"
  replay := 13028
  basis := "按传票依据、原通知例外和请求材料判断标识与检索信息义务。协助征收的例外仍须标识，账册、文件和其他数据均属记录。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7609", "https://www.govinfo.gov/link/uscode/26/7602", "https://www.govinfo.gov/link/uscode/26/7612"]
  lemma := "TaxLaw.ReviewFederal.collection_exception_preserves_identification"
  rule := TaxLaw.ReviewFederal.requiredIdentification

def «US:7609#38.0» : Site where
  address := ⟨"US:7609", 38, 0⟩
  digest := "8e1beef55bb7ff6c205de42a64efaaaa401c827bfbf06f8336ca958123ef7ca3"
  locator := "US:7609/j"
  words := "Nothing in this section shall be construed to limit the Secretary’s ability to obtain information, other than by summons, through formal or informal procedures authorized by sections 7601 and 7602."
  message := "Other means of obtaining information preserved"
  sample := "credits-us-7609"
  replay := 13028
  basis := "检查可行的辖区调查、税务目的下对相关材料的检查或当事人宣誓证言。§7609 不限制这些另有授权的非传票程序。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7609", "https://www.govinfo.gov/link/uscode/26/7601", "https://www.govinfo.gov/link/uscode/26/7602"]
  lemma := "TaxLaw.ReviewFederal.savings_does_not_extend_to_summons"
  rule := TaxLaw.ReviewFederal.otherInquiry

def «US:7610#6.0» : Site where
  address := ⟨"US:7610", 6, 0⟩
  digest := "a6b5f4e01860a1dff6a86afc1006440b2e9838e5e269121765bd7e5e5473b451"
  locator := "US:7610/c"
  words := "This section applies with respect to any summons authorized under section 6420(e)(2), 6421(g)(2), 6427(j)(2), or 7602."
  message := "§§6420, 6421, 6427, 7602"
  sample := "credits-us-7610"
  replay := 13029
  basis := "核对四类授权条文，按原模型合计出庭费、里程和可报销的直接检索费用。本人对资料有产权或由本人与代理人应召的，剔除记录费用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7610", "https://www.govinfo.gov/link/uscode/26/6420", "https://www.govinfo.gov/link/uscode/26/6421", "https://www.govinfo.gov/link/uscode/26/6427", "https://www.govinfo.gov/link/uscode/26/7602"]
  lemma := "TaxLaw.ReviewFederal.proprietary_interest_removes_only_record_cost"
  rule := TaxLaw.ReviewFederal.witnessCosts

def «US:7611#59.0» : Site where
  address := ⟨"US:7611", 59, 0⟩
  digest := "34c287e9cf9f15c48d099c6e8d226dffad6eb3809001104b9b3ca727fe8e251f"
  locator := "US:7611/g"
  words := "Any final report of an agent of the Internal Revenue Service shall be treated as a determination of the Secretary under paragraph (1) of section 7428(a), and any church receiving such a report shall be treated for purposes of sections 7428 and 7430 as having exhausted the administrative remedies available to it."
  message := "Final agent report disclosure"
  sample := "credits-us-7611"
  replay := 13038
  basis := "IRS 专员的最终报告视作 §7428(a)(1) 决定。教会收到该报告才产生 §§7428、7430 视作已穷尽行政救济的效果。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7611", "https://www.govinfo.gov/link/uscode/26/7428", "https://www.govinfo.gov/link/uscode/26/7430"]
  lemma := "TaxLaw.ReviewFederal.receipt_needed_for_exhaustion"
  rule := TaxLaw.ReviewFederal.churchReport

def «US:7612#19.0» : Site where
  address := ⟨"US:7612", 19, 0⟩
  digest := "49dd53646d700915d16dd1135877977f024a68879e09ec3dcf0295c9c16c99e5"
  locator := "US:7612/c/1"
  words := "In any court proceeding to enforce a summons for any portion of software, the court may receive evidence and issue any order necessary to prevent the disclosure of trade secrets or other confidential information with respect to such software, including requiring that any information be placed under seal to be opened only as directed by the court."
  message := "Protective order"
  sample := "credits-us-7612"
  replay := 13039
  basis := "核对软件传票执行诉讼、商业秘密或其他机密资料、必要性认定及法院封存命令。依令封存的资料只有法院指示才能启封。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7612"]
  lemma := "TaxLaw.ReviewFederal.only_court_opens_seal"
  rule := TaxLaw.ReviewFederal.softwareOrders

def «US:7613#1.0» : Site where
  address := ⟨"US:7613", 1, 0⟩
  digest := "1c12d69e24ddbed7f1bff0611697bd93e3dff56893a1c8a5a1c4480b039e5cc1"
  locator := "US:7613/a/1"
  words := "Wagering, see section 4423."
  message := "§4423"
  sample := "credits-us-7613"
  replay := 13033
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:4423 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7613", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/4423"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:4423"]

def «US:7623#26.0» : Site where
  address := ⟨"US:7623", 26, 0⟩
  digest := "5cee80a1fa228068a834639f52309e0342623476fbf0c4d5f123161517c8d7ca"
  locator := "US:7623/d/2/B/i"
  words := "An action under subparagraph (A)(i) shall be governed under the rules and procedures set forth in section 42121(b) of title 49 , United States Code."
  message := "49 USC §42121(b) procedures, notice and proof with statutory substitutions"
  sample := "credits-us-7623"
  replay := 13036
  basis := "将 §42121(b) 的初步证据和相同行为抗辩用于税务举报报复投诉。须通知被指名者和雇主，并按收件、告知和听证日计算调查、异议、终局命令的普通时限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7623", "https://www.govinfo.gov/link/uscode/49/42121", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.104", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.109", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.114"]
  lemma := "TaxLaw.ReviewFederal.rebuttal_blocks_investigation_or_relief"
  rule := TaxLaw.ReviewFederal.retaliation

def «US:7623#27.0» : Site where
  address := ⟨"US:7623", 27, 0⟩
  digest := "5cee80a1fa228068a834639f52309e0342623476fbf0c4d5f123161517c8d7ca"
  locator := "US:7623/d/2/B/ii"
  words := "Notification made under section 42121(b)(1) of title 49 , United States Code, shall be made to the person named in the complaint and to the employer."
  message := "49 USC §42121(b) procedures, notice and proof with statutory substitutions"
  sample := "credits-us-7623"
  replay := 13036
  basis := "将 §42121(b) 的初步证据和相同行为抗辩用于税务举报报复投诉。须通知被指名者和雇主，并按收件、告知和听证日计算调查、异议、终局命令的普通时限。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7623", "https://www.govinfo.gov/link/uscode/49/42121", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.104", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.109", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.114"]
  lemma := "TaxLaw.ReviewFederal.rebuttal_blocks_investigation_or_relief"
  rule := TaxLaw.ReviewFederal.retaliation

def «US:7623#28.0» : Site where
  address := ⟨"US:7623", 28, 0⟩
  digest := "5cee80a1fa228068a834639f52309e0342623476fbf0c4d5f123161517c8d7ca"
  locator := "US:7623/d/2/B/iii"
  words := "An action brought under subparagraph (A)(ii) shall be governed by the legal burdens of proof set forth in section 42121(b) of title 49 , United States Code, except that in applying such section—"
  message := "49 USC §42121(b) procedures, notice and proof with statutory substitutions"
  sample := "credits-us-7623"
  replay := 13036
  basis := "用 §7623(d)(1) 的行为和违反事项替代航空条文。核对 180 日投诉、无恶意拖延的逾期重审、举报渠道、贡献因素优势证据及清楚且令人信服的雇主抗辩。胜诉接回复职及双倍补薪。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7623", "https://www.govinfo.gov/link/uscode/49/42121", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.104", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.109", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.114"]
  lemma := "TaxLaw.ReviewFederal.delay_and_protected_conduct"
  rule := TaxLaw.ReviewFederal.retaliation

def «US:7623#29.0» : Site where
  address := ⟨"US:7623", 29, 0⟩
  digest := "5cee80a1fa228068a834639f52309e0342623476fbf0c4d5f123161517c8d7ca"
  locator := "US:7623/d/2/B/iii/I"
  words := "“behavior described in paragraph (1)” shall be substituted for “behavior described in paragraphs (1) through (4) of subsection (a)” each place it appears in paragraph (2)(B) thereof, and"
  message := "49 USC §42121(b) procedures, notice and proof with statutory substitutions"
  sample := "credits-us-7623"
  replay := 13036
  basis := "用 §7623(d)(1) 的行为和违反事项替代航空条文。核对 180 日投诉、无恶意拖延的逾期重审、举报渠道、贡献因素优势证据及清楚且令人信服的雇主抗辩。胜诉接回复职及双倍补薪。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7623", "https://www.govinfo.gov/link/uscode/49/42121", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.104", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.109", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.114"]
  lemma := "TaxLaw.ReviewFederal.delay_and_protected_conduct"
  rule := TaxLaw.ReviewFederal.retaliation

def «US:7623#30.0» : Site where
  address := ⟨"US:7623", 30, 0⟩
  digest := "5cee80a1fa228068a834639f52309e0342623476fbf0c4d5f123161517c8d7ca"
  locator := "US:7623/d/2/B/iii/II"
  words := "“a violation of paragraph (1)” shall be substituted for “a violation of subsection (a)” each place it appears."
  message := "49 USC §42121(b) procedures, notice and proof with statutory substitutions"
  sample := "credits-us-7623"
  replay := 13036
  basis := "用 §7623(d)(1) 的行为和违反事项替代航空条文。核对 180 日投诉、无恶意拖延的逾期重审、举报渠道、贡献因素优势证据及清楚且令人信服的雇主抗辩。胜诉接回复职及双倍补薪。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7623", "https://www.govinfo.gov/link/uscode/49/42121", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.104", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.109", "https://www.osha.gov/laws-regs/regulations/standardnumber/1989/1989.114"]
  lemma := "TaxLaw.ReviewFederal.delay_and_protected_conduct"
  rule := TaxLaw.ReviewFederal.retaliation

def «US:7652#1.0» : Site where
  address := ⟨"US:7652", 1, 0⟩
  digest := "c6b4b7b71293fd20c74631ef1034656e5b3d57b8b4a2e22df83fa51304309b66"
  locator := "US:7652/a/2"
  words := "The Secretary shall by regulations prescribe the mode and time for payment and collection of the tax described in paragraph (1), including any discretionary method described in section 6302(b) and (c). Such regulations shall authorize the payment of such tax before shipment from Puerto Rico, and the provisions of section 7651(2)(B) shall be applicable to the payment and collection of such tax in Puerto Rico."
  message := "Regulated collection"
  sample := "credits-us-7652"
  replay := 13041
  basis := "核验波多黎各制造、计划入美并供消费或销售及 §5314 例外。订规须容许装运前预付，并适用州的征管规则。货物入境提取后按国内同类税额减预缴额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7652", "https://www.govinfo.gov/link/uscode/26/5314", "https://www.govinfo.gov/link/uscode/26/6302", "https://www.govinfo.gov/link/uscode/26/7651"]
  lemma := "TaxLaw.ReviewFederal.before_arrival_and_exception"
  rule := TaxLaw.ReviewFederal.islandPrepayment

def «US:7654#8.0» : Site where
  address := ⟨"US:7654", 8, 0⟩
  digest := "9c438d4b45a66b89fea5f5a59092eebc74043d3bb1d750128a7afb0f314128aa"
  locator := "US:7654/e"
  words := "The Secretary shall prescribe such regulations as may be necessary to carry out the provisions of this section and sections 931 and 932, including regulations prohibiting the rebate of taxes covered over which are allocable to United States source income and prescribing the information which the individuals to whom such sections may apply shall furnish to the Secretary."
  message := "US-source rebate and information regulations"
  sample := "credits-us-7654"
  replay := 13043
  basis := "复用属地账户净划转。给定按美国来源分配的已划转税额，检查返还申请是否超过各来源金额，禁止返还美国来源部分，列明 §§931、932 报告规章义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7654", "https://www.govinfo.gov/link/uscode/26/931", "https://www.govinfo.gov/link/uscode/26/932"]
  lemma := "TaxLaw.ReviewFederal.other_rebates_cannot_exceed_other_tax"
  rule := TaxLaw.ReviewFederal.noUSRebate

def «US:7655#1.0» : Site where
  address := ⟨"US:7655", 1, 0⟩
  digest := "2a91fd4dec3dbc100b61c89aeac44d1ec30946c768294d4c1f8f6b9689bef054"
  locator := "US:7655/a/1"
  words := "Chapter 2, relating to self-employment tax;"
  message := "Ch. 2"
  sample := "credits-us-7655"
  replay := 13044
  basis := "总句设 see 索引，第 1 项指向第 2 章自雇税。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7655", "https://www.govinfo.gov/link/uscode/26/7806"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["26 USC ch. 2"]

def «US:7701#431.0» : Site where
  address := ⟨"US:7701", 431, 0⟩
  digest := "45825e5fc0edabe86abe5c9f110404c26e56df402a8a192a59cac2ed1a79be31"
  locator := "US:7701/e/6"
  words := "The Secretary may prescribe such regulations as may be necessary or appropriate to carry out the provisions of this subsection."
  message := "Service and leasing regulations"
  sample := "credits-us-7701"
  replay := 13130
  basis := "财政部有权就租赁与服务的分类制定规则。优先适用 §7701(e)(5) 的低收入住房排除，再核对法定服务设施及经营、经济负担或固定价买断等例外。落入一般权衡时列明六项因素并保留待核。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7701", "https://www.govinfo.gov/link/uscode/26/48", "https://www.govinfo.gov/link/uscode/26/1250", "https://www.govinfo.gov/link/uscode/26/501", "https://www.govinfo.gov/link/uscode/26/168"]
  lemma := "TaxLaw.ReviewFederal.statutory_service_lost_at_fixed_sale"
  rule := TaxLaw.ReviewFederal.serviceRegulations

def «US:7702A#21.0» : Site where
  address := ⟨"US:7702A", 21, 0⟩
  digest := "7e716afe98c1ccdda2859faf472d061792cc1ab3e4a6f9e859bdaeca9fd9de0c"
  locator := "US:7702A/c/5"
  words := "The Secretary may by regulations prescribe rules for taking into account expenses solely attributable to the collection of premiums paid more frequently than annually."
  message := "Permitted collection cost adjustments"
  sample := "credits-us-7702a"
  replay := 13112
  basis := "§7702A(c)(5) 仅授权对一年多次收费且仅归因于收款的费用制定规则。算出授权范围内的数额。若需据此实际调整七缴保费，仍要求可适用的法规。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702A"]
  lemma := "TaxLaw.ReviewFederal.solely_collection_and_subannual"
  rule := TaxLaw.ReviewFederal.collectionAuthority

def «US:7702A#37.0» : Site where
  address := ⟨"US:7702A", 37, 0⟩
  digest := "7e716afe98c1ccdda2859faf472d061792cc1ab3e4a6f9e859bdaeca9fd9de0c"
  locator := "US:7702A/e/3"
  words := "Except as otherwise provided in this section, terms used in this section shall have the same meaning as when used in section 7702."
  message := "§7702 definitions"
  sample := "credits-us-7702a"
  replay := 13112
  basis := "沿用原保单的 §7702 资格计算，再用 §7702A 特定的已缴金额、保单年及附息退还规则判定七缴测试与修订型两全保险合同。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702A", "https://www.govinfo.gov/link/uscode/26/7702", "https://www.govinfo.gov/link/uscode/26/72"]
  lemma := "TaxLaw.ReviewFederal.same_life_status_separate_mec_refund"
  rule := TaxLaw.ReviewFederal.policyMeaning

def «US:7702B#100.0» : Site where
  address := ⟨"US:7702B", 100, 0⟩
  digest := "f19a7783d3fada7df881810b86c16f9ec633a4dd251d55cb8f664c90f51a95ca"
  locator := "US:7702B/g/2/B"
  words := "For purposes of this paragraph—"
  message := "Applicable model provisions and Secretary's determination"
  sample := "credits-us-7702b"
  replay := 13113
  basis := "以 1993 年 1 月 NAIC 长期护理示范法和示范规则为准，从列名条款沿有记录的必要实施关系传递。另列 §4980C 对发行人的要求，保留通胀保障拒绝签字的法定例外。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702B", "https://www.govinfo.gov/link/uscode/26/4980C", "https://www.ecfr.gov/current/title-26/section-1.7702B-1"]
  lemma := "TaxLaw.ReviewFederal.necessary_links_extend_only_listed_roots"
  rule := TaxLaw.ReviewFederal.longCareStandard

def «US:7702B#101.0» : Site where
  address := ⟨"US:7702B", 101, 0⟩
  digest := "f19a7783d3fada7df881810b86c16f9ec633a4dd251d55cb8f664c90f51a95ca"
  locator := "US:7702B/g/2/B/i"
  words := "The terms “model regulation” and “model Act” mean the long-term care insurance model regulation, and the long-term care insurance model Act, respectively, promulgated by the National Association of Insurance Commissioners (as adopted as of January 1993)."
  message := "Applicable model provisions and Secretary's determination"
  sample := "credits-us-7702b"
  replay := 13113
  basis := "以 1993 年 1 月 NAIC 长期护理示范法和示范规则为准，从列名条款沿有记录的必要实施关系传递。另列 §4980C 对发行人的要求，保留通胀保障拒绝签字的法定例外。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702B", "https://www.govinfo.gov/link/uscode/26/4980C", "https://www.ecfr.gov/current/title-26/section-1.7702B-1"]
  lemma := "TaxLaw.ReviewFederal.necessary_links_extend_only_listed_roots"
  rule := TaxLaw.ReviewFederal.longCareStandard

def «US:7702B#102.0» : Site where
  address := ⟨"US:7702B", 102, 0⟩
  digest := "f19a7783d3fada7df881810b86c16f9ec633a4dd251d55cb8f664c90f51a95ca"
  locator := "US:7702B/g/2/B/ii"
  words := "Any provision of the model regulation or model Act listed under clause (i) or (ii) of subparagraph (A) shall be treated as including any other provision of such regulation or Act necessary to implement the provision."
  message := "Applicable model provisions and Secretary's determination"
  sample := "credits-us-7702b"
  replay := 13113
  basis := "以 1993 年 1 月 NAIC 长期护理示范法和示范规则为准，从列名条款沿有记录的必要实施关系传递。另列 §4980C 对发行人的要求，保留通胀保障拒绝签字的法定例外。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702B", "https://www.govinfo.gov/link/uscode/26/4980C", "https://www.ecfr.gov/current/title-26/section-1.7702B-1"]
  lemma := "TaxLaw.ReviewFederal.necessary_links_extend_only_listed_roots"
  rule := TaxLaw.ReviewFederal.longCareStandard

def «US:7702B#103.0» : Site where
  address := ⟨"US:7702B", 103, 0⟩
  digest := "f19a7783d3fada7df881810b86c16f9ec633a4dd251d55cb8f664c90f51a95ca"
  locator := "US:7702B/g/2/B/iii"
  words := "For purposes of this section and section 4980C, the determination of whether any requirement of a model regulation or the model Act has been met shall be made by the Secretary."
  message := "Applicable model provisions and Secretary's determination"
  sample := "credits-us-7702b"
  replay := 13113
  basis := "认定权属财政部。逐项核对更严格州法的履行记录，并对 1999-12-10 后出单适用平行州法与表单的实质相似规则。州法更严却未达标须回查联邦标准，有冲突或证据不足则明示。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7702B", "https://www.govinfo.gov/link/uscode/26/4980C", "https://www.ecfr.gov/current/title-26/section-1.7702B-1"]
  lemma := "TaxLaw.ReviewFederal.stricter_failure_requires_federal_comparison"
  rule := TaxLaw.ReviewFederal.longCareStandard

def «US:7705#38.0» : Site where
  address := ⟨"US:7705", 38, 0⟩
  digest := "f1405ee77ff152774c56bf83433405f6589c0fe8018e885bc4fdf38b59eefe1e"
  locator := "US:7705/g"
  words := "Except to the extent necessary for purposes of section 3511, nothing in this section shall be construed to affect the determination of who is an employee or employer for purposes of this title."
  message := "§3511 employer treatment"
  sample := "credits-us-7705"
  replay := 13115
  basis := "沿用 §3511 对认证机构和书面合同的测试，补查 IRS 通报、停权期间新签、撤销或终止。按客户、地点及季度测试 85% 和善意认定。排他责任仅及现场员工由机构支付的工资。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7705", "https://www.govinfo.gov/link/uscode/26/3511", "https://www.ecfr.gov/current/title-26/section-31.3511-1", "https://www.ecfr.gov/current/title-26/section-301.7705-1", "https://www.irs.gov/tax-professionals/cpeo-public-listings"]
  lemma := "TaxLaw.ReviewFederal.threshold_once_in_quarter"
  rule := TaxLaw.ReviewFederal.employerScope

def «US:7705#39.0» : Site where
  address := ⟨"US:7705", 39, 0⟩
  digest := "f1405ee77ff152774c56bf83433405f6589c0fe8018e885bc4fdf38b59eefe1e"
  locator := "US:7705/h"
  words := "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section."
  message := "§3511 employer treatment"
  sample := "credits-us-7705"
  replay := 13115
  basis := "列明财政部制定认证规则的职责。对持续认证的机构，以控制集团应计的雇佣税为基础复用保证金计算，核对跨 4 月 1 日更换的基础年度、上下限和实缴额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7705", "https://www.govinfo.gov/link/uscode/26/3511", "https://www.ecfr.gov/current/title-26/section-301.7705-1", "https://www.ecfr.gov/current/title-26/section-301.7705-2", "https://www.irs.gov/tax-professionals/certified-professional-employer-organizations-what-you-need-to-know"]
  lemma := "TaxLaw.ReviewFederal.bond_april_rollover"
  rule := TaxLaw.ReviewFederal.certificationRules

def «US:7802#24.0» : Site where
  address := ⟨"US:7802", 24, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/i"
  words := "In addition to any restriction under section 205(c) of title 18 , United States Code, except as provided in subsections (d) through (i) of section 205 of such title, such individual (except in the proper discharge of official duties) shall not, with or without compensation, represent anyone to or before any officer or employee of—"
  message := "Outside representation restrictions"
  sample := "credits-us-7802"
  replay := 13128
  basis := "对在任的两类受任特别政府雇员，在 §205(c) 的原限制之外核对额外代理禁令。逐项处理无偿人事或组织代理、家庭和信托、合同、证言与劳资例外。涉及总统提名豁免时要求书面范围。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/205"]
  lemma := "TaxLaw.ReviewFederal.unpaid_employee_majority"
  rule := TaxLaw.ReviewFederal.boardRepresentation

def «US:7802#25.0» : Site where
  address := ⟨"US:7802", 25, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/i/I"
  words := "the Oversight Board or the Internal Revenue Service on any matter;"
  message := "Outside representation restrictions"
  sample := "credits-us-7802"
  replay := 13128
  basis := "按具体事项、本人参与和本机构最近 365 日的服务天数核对 §205(c)。另按对象区分 IRS 或监督委员会的一切事项、财政部税法或 IRS 管理经营事项，以及司法部相关诉讼。付酬与无偿均受额外禁令和法定例外约束。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/205"]
  lemma := "TaxLaw.ReviewFederal.broader_than_specific_party_rule"
  rule := TaxLaw.ReviewFederal.boardRepresentation

def «US:7802#26.0» : Site where
  address := ⟨"US:7802", 26, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/i/II"
  words := "the Department of the Treasury on any matter involving the internal revenue laws or involving the management or operations of the Internal Revenue Service; or"
  message := "Outside representation restrictions"
  sample := "credits-us-7802"
  replay := 13128
  basis := "按具体事项、本人参与和本机构最近 365 日的服务天数核对 §205(c)。另按对象区分 IRS 或监督委员会的一切事项、财政部税法或 IRS 管理经营事项，以及司法部相关诉讼。付酬与无偿均受额外禁令和法定例外约束。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/205"]
  lemma := "TaxLaw.ReviewFederal.broader_than_specific_party_rule"
  rule := TaxLaw.ReviewFederal.boardRepresentation

def «US:7802#27.0» : Site where
  address := ⟨"US:7802", 27, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/i/III"
  words := "the Department of Justice with respect to litigation involving a matter described in subclause (I) or (II)."
  message := "Outside representation restrictions"
  sample := "credits-us-7802"
  replay := 13128
  basis := "按具体事项、本人参与和本机构最近 365 日的服务天数核对 §205(c)。另按对象区分 IRS 或监督委员会的一切事项、财政部税法或 IRS 管理经营事项，以及司法部相关诉讼。付酬与无偿均受额外禁令和法定例外约束。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/205"]
  lemma := "TaxLaw.ReviewFederal.broader_than_specific_party_rule"
  rule := TaxLaw.ReviewFederal.boardRepresentation

def «US:7802#28.0» : Site where
  address := ⟨"US:7802", 28, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/ii"
  words := "For purposes of section 203 of such title—"
  message := "Verify §203 compensation exception"
  sample := "credits-us-7802"
  replay := 13128
  basis := "在任的 §7802(b)(1)(A) 或 (D) 类特别政府雇员分享他人代理所得报酬时，分别列示 §203(a)(1) 对受款人与 §203(a)(2) 对给款人的共享例外金额。本人服务所得另核 §203。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/203"]
  lemma := "TaxLaw.ReviewFederal.personal_services_outside_sharing"
  rule := TaxLaw.ReviewFederal.sharedFees

def «US:7802#29.0» : Site where
  address := ⟨"US:7802", 29, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/ii/I"
  words := "such individual shall not be subject to the restrictions of subsection (a)(1) thereof for sharing in compensation earned by another for representations on matters covered by such section, and"
  message := "Verify §203 compensation exception"
  sample := "credits-us-7802"
  replay := 13128
  basis := "在任的 §7802(b)(1)(A) 或 (D) 类特别政府雇员分享他人代理所得报酬时，分别列示 §203(a)(1) 对受款人与 §203(a)(2) 对给款人的共享例外金额。本人服务所得另核 §203。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/203"]
  lemma := "TaxLaw.ReviewFederal.personal_services_outside_sharing"
  rule := TaxLaw.ReviewFederal.sharedFees

def «US:7802#30.0» : Site where
  address := ⟨"US:7802", 30, 0⟩
  digest := "e8661878d3a81165da580fe25e813d30a60f0aecbe0471e18e592c2c94bb1648"
  locator := "US:7802/b/3/C/ii/II"
  words := "a person shall not be subject to the restrictions of subsection (a)(2) thereof for sharing such compensation with such individual."
  message := "Verify §203 compensation exception"
  sample := "credits-us-7802"
  replay := 13128
  basis := "在任的 §7802(b)(1)(A) 或 (D) 类特别政府雇员分享他人代理所得报酬时，分别列示 §203(a)(1) 对受款人与 §203(a)(2) 对给款人的共享例外金额。本人服务所得另核 §203。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7802", "https://www.govinfo.gov/link/uscode/18/202", "https://www.govinfo.gov/link/uscode/18/203"]
  lemma := "TaxLaw.ReviewFederal.personal_services_outside_sharing"
  rule := TaxLaw.ReviewFederal.sharedFees

def «US:7805#11.0» : Site where
  address := ⟨"US:7805", 11, 0⟩
  digest := "2298ee3efa4ff2436c9d8e5c5391a668ce2e92faa39820675f25cfdacdf2ff3f"
  locator := "US:7805/b/8"
  words := "The Secretary may prescribe the extent, if any, to which any ruling (including any judicial decision or any administrative determination other than by regulation) relating to the internal revenue laws shall be applied without retroactive effect."
  message := "Confirm Treasury ruling, directions and forms"
  sample := "credits-us-7805"
  replay := 13122
  basis := "区分司法或行政裁定、法规。财政部可限制裁定的追溯效力。对于私人裁定，核对撤回或修改时的事实差异、法律变化、拟议交易、善意依赖和损害。罕见情形和个别救济仍取决于实际决定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7805", "https://www.irs.gov/irb/2025-01_IRB", "https://www.ecfr.gov/current/title-26/section-601.201"]
  lemma := "TaxLaw.ReviewFederal.adverse_reliance_insufficient"
  rule := TaxLaw.ReviewFederal.regulatoryDiscretion

def «US:7805#12.0» : Site where
  address := ⟨"US:7805", 12, 0⟩
  digest := "2298ee3efa4ff2436c9d8e5c5391a668ce2e92faa39820675f25cfdacdf2ff3f"
  locator := "US:7805/c"
  words := "The Secretary shall prepare and distribute all the instructions, regulations, directions, forms, blanks, stamps, and other matters pertaining to the assessment and collection of internal revenue."
  message := "Confirm Treasury ruling, directions and forms"
  sample := "credits-us-7805"
  replay := 13122
  basis := "对每项有关国内税核定或征收的资料，按编制与分发记录分别列出尚待财政部完成的义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7805"]
  lemma := "TaxLaw.ReviewFederal.preparation_leaves_delivery"
  rule := TaxLaw.ReviewFederal.distributionRules

def «US:7872#92.0» : Site where
  address := ⟨"US:7872", 92, 0⟩
  digest := "fbed9fdb96d30b62c0bc77cb816f82c3a1a7262244a4d8f9e32ac1294dffe606"
  locator := "US:7872/i/1"
  words := "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section, including—"
  message := "Confirm market and actual period interest terms for both parties"
  sample := "credits-us-7872"
  replay := 13118
  basis := "财政部应规定必要调整、双方一致处理和对税额影响不显著的交易类别豁免。实际校验对公众同条件出借、符合惯例和安排主要目的之一为避税时的例外。本入口将原法规豁免字段解释为 §1.7872-5T(b) 所列其他类别，安排避税例外适用于该款全部类别。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7872", "https://www.ecfr.gov/current/title-26/section-1.7872-5T"]
  lemma := "TaxLaw.ReviewFederal.public_offer_avoidance"
  rule := TaxLaw.ReviewFederal.loanConsistency

def «US:7872#93.0» : Site where
  address := ⟨"US:7872", 93, 0⟩
  digest := "fbed9fdb96d30b62c0bc77cb816f82c3a1a7262244a4d8f9e32ac1294dffe606"
  locator := "US:7872/i/1/A"
  words := "regulations providing that where, by reason of varying rates of interest, conditional interest payments, waivers of interest, disposition of the lender’s or borrower’s interest in the loan, or other circumstances, the provisions of this section do not carry out the purposes of this section, adjustments to the provisions of this section will be made to the extent necessary to carry out the purposes of this section,"
  message := "Confirm market and actual period interest terms for both parties"
  sample := "credits-us-7872"
  replay := 13118
  basis := "列明变息、附条件、免息或转让等导致立法目的落空时的调整职责。对 2025 年个人借款且同年豁免的分摊保费贷款，按适用联邦利率封顶，并用当年 37% 及按日复利的 7% 算延付附加额，结果取最近美分。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7872", "https://www.ecfr.gov/current/title-26/section-1.7872-15", "https://www.govinfo.gov/link/uscode/26/1", "https://www.govinfo.gov/link/uscode/26/6621", "https://www.irs.gov/payments/quarterly-interest-rates", "https://www.irs.gov/pub/irs-drop/rp-24-40.pdf"]
  lemma := "TaxLaw.ReviewFederal.capped_waiver_and_exceptions"
  rule := TaxLaw.ReviewFederal.interestWaiver

def «US:7872#94.0» : Site where
  address := ⟨"US:7872", 94, 0⟩
  digest := "fbed9fdb96d30b62c0bc77cb816f82c3a1a7262244a4d8f9e32ac1294dffe606"
  locator := "US:7872/i/1/B"
  words := "regulations for the purpose of assuring that the positions of the borrower and lender are consistent as to the application (or nonapplication) of this section, and"
  message := "Confirm market and actual period interest terms for both parties"
  sample := "credits-us-7872"
  replay := 13118
  basis := "分别对照借款人和贷款人对 §7872 适用性的申报立场与原所得税算法。双方立场一致和双方均符合计算结果分别给出。本入口将原法规豁免字段解释为 §1.7872-5T(b) 所列其他类别，安排避税例外适用于该款全部类别。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7872", "https://www.ecfr.gov/current/title-26/section-1.7872-5T"]
  lemma := "TaxLaw.ReviewFederal.both_positions_can_be_wrong"
  rule := TaxLaw.ReviewFederal.loanConsistency

def «US:7874#14.0» : Site where
  address := ⟨"US:7874", 14, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/c/1"
  words := "The term “expanded affiliated group” means an affiliated group as defined in section 1504(a) but without regard to section 1504(b)(3), except that section 1504(a) shall be applied by substituting “more than 50 percent” for “at least 80 percent” each place it appears."
  message := "Expanded group uses more than 50 percent"
  sample := "credits-us-7874"
  replay := 13119
  basis := "从共同母公司起逐层汇总直接持股，复用 §1504(a) 排除优先股类别，保留外国公司。对每一环同时要求表决权和价值严格超过一半。其他资格排除和特别纳入事先按 §1504(b)、(c) 确定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.govinfo.gov/link/uscode/26/1504", "https://www.ecfr.gov/current/title-26/section-1.7874-2"]
  lemma := "TaxLaw.ReviewFederal.both_majorities_required"
  rule := TaxLaw.ReviewFederal.expandedGroup

def «US:7874#21.0» : Site where
  address := ⟨"US:7874", 21, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/c/6"
  words := "The Secretary shall prescribe such regulations as may be appropriate to determine whether a corporation is a surrogate foreign corporation, including regulations—"
  message := "Confirm stock adjustments"
  sample := "credits-us-7874"
  replay := 13119
  basis := "境外收购方在收购后就一笔期权或类似权益，扣除行权价格和重复权益。分别检查概率极低及发行、取得、转让时的避税目的对价值与票数的不同影响。对其他项已调整的持股重算 60% 和 80% 门槛。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-2"]
  lemma := "TaxLaw.ReviewFederal.options_cross_domestic_threshold"
  rule := TaxLaw.ReviewFederal.acquirerOption

def «US:7874#22.0» : Site where
  address := ⟨"US:7874", 22, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/c/6/A"
  words := "to treat warrants, options, contracts to acquire stock, convertible debt interests, and other similar interests as stock, and"
  message := "Confirm stock adjustments"
  sample := "credits-us-7874"
  replay := 13119
  basis := "境外收购方在收购后就一笔期权或类似权益，扣除行权价格和重复权益。分别检查概率极低及发行、取得、转让时的避税目的对价值与票数的不同影响。对其他项已调整的持股重算 60% 和 80% 门槛。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-2"]
  lemma := "TaxLaw.ReviewFederal.options_cross_domestic_threshold"
  rule := TaxLaw.ReviewFederal.acquirerOption

def «US:7874#23.0» : Site where
  address := ⟨"US:7874", 23, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/c/6/B"
  words := "to treat stock as not stock."
  message := "Confirm stock adjustments"
  sample := "credits-us-7874"
  replay := 13119
  basis := "对相关的现金发行，检查是否给境内被收购实体之外的人、是否因原持股而取得。按资产增加或负债减少额扣除对应分母价值，核对两个低于 5% 的条件和避税例外。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-4", "https://www.govinfo.gov/link/uscode/26/318", "https://www.govinfo.gov/link/uscode/26/304"]
  lemma := "TaxLaw.ReviewFederal.cash_issue_de_minimis_boundary"
  rule := TaxLaw.ReviewFederal.stockOmission

def «US:7874#45.0» : Site where
  address := ⟨"US:7874", 45, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/e/3"
  words := "Rules similar to the rules of paragraphs (3) and (4) of section 860E(a) shall apply for purposes of subsection (a)."
  message := "§860E carryover treatment"
  sample := "credits-us-7874"
  replay := 13119
  basis := "沿用原 2025 年实体认定。在适用期间按 §860E(a)(3)、(4) 类推，从亏损和扣除基数剔除倒置收益，计算应税所得、最低税所得的收益下限。其余调整先行输入，单位为美元。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.govinfo.gov/link/uscode/26/860E", "https://www.govinfo.gov/link/uscode/26/172", "https://www.govinfo.gov/link/uscode/26/55"]
  lemma := "TaxLaw.ReviewFederal.loss_preserved_under_minimum"
  rule := TaxLaw.ReviewFederal.inversionLossRules

def «US:7874#51.0» : Site where
  address := ⟨"US:7874", 51, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/g"
  words := "The Secretary shall provide such regulations as are necessary to carry out this section, including regulations providing for such adjustments to the application of this section as are necessary to prevent the avoidance of the purposes of this section, including the avoidance of such purposes through—"
  message := "Anti-avoidance rules for intermediaries and group members"
  sample := "credits-us-7874"
  replay := 13119
  basis := "收购中因原境内所有权取得的股份转售后仍须追踪。按同权股票市值计算转售部分，核对美国或外国母公司集团的存续、内部重组及失去控制的例外。两个分数依次为对持股分子、分母的贡献，仍须适用其他优先排除条款。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-5", "https://www.ecfr.gov/current/title-26/section-1.7874-6", "https://www.ecfr.gov/current/title-26/section-1.7874-1"]
  lemma := "TaxLaw.ReviewFederal.status_after_related_transfer"
  rule := TaxLaw.ReviewFederal.acquisitionTransfer

def «US:7874#52.0» : Site where
  address := ⟨"US:7874", 52, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/g/1"
  words := "the use of related persons, pass-through or other noncorporate entities, or other intermediaries, or"
  message := "Anti-avoidance rules for intermediaries and group members"
  sample := "credits-us-7874"
  replay := 13119
  basis := "规定防止利用关联人或中介规避。对于合伙企业中转持股，按 K 分章的份额穿透到合伙人，再以归属后的集团价值比例是否超过一半判定其在 §1.7874-6 项下是否视为成员公司。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-1", "https://www.ecfr.gov/current/title-26/section-1.7874-6"]
  lemma := "TaxLaw.ReviewFederal.intermediate_partnership_threshold"
  rule := TaxLaw.ReviewFederal.partnershipStock

def «US:7874#53.0» : Site where
  address := ⟨"US:7874", 53, 0⟩
  digest := "0af7adab1f115e9b6eec9eb90239e6c059529031a9ab51729f74fac694a11ec4"
  locator := "US:7874/g/2"
  words := "transactions designed to have persons cease to be (or not become) members of expanded affiliated groups or related persons."
  message := "Anti-avoidance rules for intermediaries and group members"
  sample := "credits-us-7874"
  replay := 13119
  basis := "收购中因原境内所有权取得的股份转售后仍须追踪。按同权股票市值计算转售部分，核对美国或外国母公司集团的存续、内部重组及失去控制的例外。两个分数依次为对持股分子、分母的贡献，仍须适用其他优先排除条款。"
  sources := ["https://www.govinfo.gov/link/uscode/26/7874", "https://www.ecfr.gov/current/title-26/section-1.7874-5", "https://www.ecfr.gov/current/title-26/section-1.7874-6", "https://www.ecfr.gov/current/title-26/section-1.7874-1"]
  lemma := "TaxLaw.ReviewFederal.status_after_related_transfer"
  rule := TaxLaw.ReviewFederal.acquisitionTransfer

def «US:8021#0.0» : Site where
  address := ⟨"US:8021", 0, 0⟩
  digest := "c48178f0a27b44dac99306a0b39cb2b9a104d8cafe0c5577015fbab0a811144a"
  locator := "US:8021/a"
  words := "For powers of the Joint Committee to obtain and inspect income returns, see section 6103(f)."
  message := "§6103(f)"
  sample := "credits-us-8021"
  replay := 13046
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6103/f 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/8021", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6103"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6103/f"]

def «US:8022#8.0» : Site where
  address := ⟨"US:8022", 8, 0⟩
  digest := "57a5913c06d3c45224ac6047bac33cb74a110eb2f43228a85cd801f885a74f95"
  locator := "US:8022/4"
  words := "For duties of the Joint Committee relating to refunds of income and estate taxes, see section 6405."
  message := "§6405"
  sample := "credits-us-8022"
  replay := 13047
  basis := "依 §7806(a) 保留 see 引文的目标和顺序。US:6405 的自身规则须在所引条款下适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/8022", "https://www.govinfo.gov/link/uscode/26/7806", "https://www.govinfo.gov/link/uscode/26/6405"]
  lemma := "TaxLaw.ReviewEvidence.points_only"
  rule := TaxLaw.ReviewEvidence.see ["US:6405"]

def «US:9006#0.0» : Site where
  address := ⟨"US:9006", 0, 0⟩
  digest := "c711a54f575ea60a8735dc793c4fccab8d334598e2478de2db31aec874e1c461"
  locator := "US:9006/a"
  words := "There is hereby established on the books of the Treasury of the United States a special fund to be known as the “Presidential Election Campaign Fund”. The Secretary of the Treasury shall, from time to time, transfer to the fund an amount not in excess of the sum of the amounts designated (subsequent to the previous Presidential election) to the fund by individuals under section 6096. There is appropriated to the fund for each fiscal year, out of amounts in the general fund of the Treasury not otherwise appropriated, an amount equal to the amounts so designated during each fiscal year, which shall remain available to the fund without fiscal year limitation."
  message := "Presidential Election Campaign Fund and §6096"
  sample := "credits-us-9006"
  replay := 13053
  basis := "按 §6096 合资格申报人的勾选数和抵减后税款算每份申报可划额。以最近选举和财政年度各自起算，避免重复转出，年度拨款无财政年截止。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9006", "https://www.govinfo.gov/link/uscode/26/6096"]
  lemma := "TaxLaw.ReviewFederal.election_and_fiscal_windows_differ"
  rule := TaxLaw.ReviewFederal.campaignFund

def «US:9037#0.0» : Site where
  address := ⟨"US:9037", 0, 0⟩
  digest := "047cbe311534d331a06123e55f8f4a4341d25bf76c2a2249f544b7764c6ed470"
  locator := "US:9037/a"
  words := "The Secretary shall maintain in the Presidential Election Campaign Fund established by section 9006(a), in addition to any account which he maintains under such section, a separate account to be known as the Presidential Primary Matching Payment Account. The Secretary shall deposit into the matching payment account, for use by the candidate of any political party who is eligible to receive payments under section 9033, the amount available after the Secretary determines that amounts for payments under section 9006(c) and for payments under section 9008(i)(2) are available for such payments."
  message := "Available after §9006 and §9008 priority"
  sample := "credits-us-9037"
  replay := 13065
  basis := "部长确认大选支出和 §9008(i)(2) 转儿科研究基金所需款项可用后，计算可转入初选配捐专户的余额。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9037", "https://www.govinfo.gov/link/uscode/26/9006", "https://www.govinfo.gov/link/uscode/26/9008", "https://www.govinfo.gov/link/uscode/26/9033"]
  lemma := "TaxLaw.ReviewFederal.matching_respects_both_priorities"
  rule := TaxLaw.ReviewFederal.primaryAccount

def «US:9041#1.0» : Site where
  address := ⟨"US:9041", 1, 0⟩
  digest := "0195ea62f47ad59b5d0fb55ea3f4ed9a4b443b6241a723aaba65cd7bb9711c75"
  locator := "US:9041/b"
  words := "The provisions of chapter 7 of title 5, United States Code, apply to judicial review of any agency action, as defined in section 551(13) of title 5 , United States Code, by the Commission."
  message := "5 USC chapter 7"
  sample := "credits-us-9041"
  replay := 13069
  basis := "按 5 USC §551(13) 的行为类别、利害关系和法定限制判断第 96 章 FEC 行为的法定复查。核对 DC 巡回上诉法院和 30 日时限，适用行政程序法的复查范围。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9041", "https://www.govinfo.gov/link/uscode/5/551", "https://www.govinfo.gov/link/uscode/5/701", "https://www.govinfo.gov/link/uscode/5/702", "https://www.govinfo.gov/link/uscode/5/704", "https://www.govinfo.gov/link/uscode/5/706", "https://www.uscourts.gov/sites/default/files/2025-02/federal-rules-of-appellate-procedure-dec-1-2024_0.pdf"]
  lemma := "TaxLaw.ReviewFederal.commission_deadline_and_forum"
  rule := TaxLaw.ReviewFederal.reviewCommission

def «US:9501#25.0» : Site where
  address := ⟨"US:9501", 25, 0⟩
  digest := "73c0a7af58e3f1686fac4d7ef7463004f84aff676d13d7dc06d7e514f5289b12"
  locator := "US:9501/d"
  words := "For purposes of the preceding sentence, any reference to section 402(i), 422, or 435 1 of the Black Lung Benefits Act shall be treated as a reference to such section as in effect immediately after the enactment of this section."
  message := "Fixed references to Black Lung Benefits Act"
  sample := "credits-us-9501"
  replay := 13079
  basis := "OLRC 编辑注指向 1981-12-29。取制定后即时的 §402(i)、§422、旧 §435，按原 SSA、劳工部非正式通知或正式复核的拒绝类别和日期核验后续获准请求，去除利息、罚金和律师费。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9501", "https://www.govinfo.gov/link/uscode/30/902", "https://www.govinfo.gov/link/uscode/30/932", "https://www.govinfo.gov/content/pkg/STATUTE-95/pdf/STATUTE-95-Pg1635.pdf", "https://uscode.house.gov/us/usc/t26/s9501/"]
  lemma := "TaxLaw.ReviewFederal.informal_denial_strict_year"
  rule := TaxLaw.ReviewFederal.blackLungVersion

def «US:9503#60.0» : Site where
  address := ⟨"US:9503", 60, 0⟩
  digest := "6d8daad1eee5f44c54e563a7a8def50308746a696ae2529909339524da9266c6"
  locator := "US:9503/d/6"
  words := "For purposes of making any estimate under paragraph (1) of net highway receipts for periods ending after the date specified in subsection (b)(1), the Secretary shall treat—"
  message := "Assume continuation at estimate-date rates"
  sample := "credits-us-9503"
  replay := 13071
  basis := "确定下一联邦财政年结束后 48 个月的起讫。跨过 (b)(1) 日期时，以估算日的五类税率乘各已扣除法定排除项的预测税基，计入假定续期的其他划款，减指定支出后比较未筹足授权。该延续假设限于预测。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9503", "https://www.govinfo.gov/link/uscode/26/4041", "https://www.govinfo.gov/link/uscode/26/4051", "https://www.govinfo.gov/link/uscode/26/4071", "https://www.govinfo.gov/link/uscode/26/4081", "https://www.govinfo.gov/link/uscode/26/4481"]
  lemma := "TaxLaw.ReviewFederal.freeze_for_entire_window"
  rule := TaxLaw.ReviewFederal.highwayForecast

def «US:9503#61.0» : Site where
  address := ⟨"US:9503", 61, 0⟩
  digest := "6d8daad1eee5f44c54e563a7a8def50308746a696ae2529909339524da9266c6"
  locator := "US:9503/d/6/A"
  words := "each expiring provision of subsection (b) which is related to appropriations or transfers to the Highway Trust Fund to have been extended through the end of the 48-month period referred to in paragraph (1)(B), and"
  message := "Assume continuation at estimate-date rates"
  sample := "credits-us-9503"
  replay := 13071
  basis := "确定下一联邦财政年结束后 48 个月的起讫。跨过 (b)(1) 日期时，以估算日的五类税率乘各已扣除法定排除项的预测税基，计入假定续期的其他划款，减指定支出后比较未筹足授权。该延续假设限于预测。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9503", "https://www.govinfo.gov/link/uscode/26/4041", "https://www.govinfo.gov/link/uscode/26/4051", "https://www.govinfo.gov/link/uscode/26/4071", "https://www.govinfo.gov/link/uscode/26/4081", "https://www.govinfo.gov/link/uscode/26/4481"]
  lemma := "TaxLaw.ReviewFederal.freeze_for_entire_window"
  rule := TaxLaw.ReviewFederal.highwayForecast

def «US:9503#62.0» : Site where
  address := ⟨"US:9503", 62, 0⟩
  digest := "6d8daad1eee5f44c54e563a7a8def50308746a696ae2529909339524da9266c6"
  locator := "US:9503/d/6/B"
  words := "with respect to each tax imposed under the sections referred to in subsection (b)(1), the rate of such tax during the 48-month period referred to in paragraph (1)(B) to be the same as the rate of such tax as in effect on the date of such estimate."
  message := "Assume continuation at estimate-date rates"
  sample := "credits-us-9503"
  replay := 13071
  basis := "确定下一联邦财政年结束后 48 个月的起讫。跨过 (b)(1) 日期时，以估算日的五类税率乘各已扣除法定排除项的预测税基，计入假定续期的其他划款，减指定支出后比较未筹足授权。该延续假设限于预测。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9503", "https://www.govinfo.gov/link/uscode/26/4041", "https://www.govinfo.gov/link/uscode/26/4051", "https://www.govinfo.gov/link/uscode/26/4071", "https://www.govinfo.gov/link/uscode/26/4081", "https://www.govinfo.gov/link/uscode/26/4481"]
  lemma := "TaxLaw.ReviewFederal.freeze_for_entire_window"
  rule := TaxLaw.ReviewFederal.highwayForecast

def «US:9509#31.0» : Site where
  address := ⟨"US:9509", 31, 0⟩
  digest := "cf03c8e28d601294dc01272558cf011713a4902308f8ea7347bb09a9366723b7"
  locator := "US:9509/f"
  words := "Any reference in this section to the Oil Pollution Act of 1990 or any other Act referred to in a subparagraph of subsection (c)(1) shall be treated as a reference to such Act as in effect on the date of the enactment of this subsection."
  message := "Dated Oil Pollution Act references"
  sample := "credits-us-9509"
  replay := 13078
  basis := "根据 OLRC 编辑注采用可能的制定日 1990-08-18，把石油污染、高海干预和水污染法相关引用映射到当日并核验输入文本有效期间。保留编辑注的日期不确定性。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9509", "https://www.govinfo.gov/link/uscode/33/2712", "https://www.govinfo.gov/link/uscode/33/1321", "https://www.govinfo.gov/link/uscode/33/1474", "https://www.govinfo.gov/link/uscode/33/1476", "https://uscode.house.gov/us/usc/t26/s9509/"]
  lemma := "TaxLaw.ReviewFederal.replacement_on_enactment_date"
  rule := TaxLaw.ReviewFederal.frozenOilReference

def «US:9701#25.0» : Site where
  address := ⟨"US:9701", 25, 0⟩
  digest := "50d75e880bea5995b60f2fee32972f783c06e110189fc73fd0984e405d00219b"
  locator := "US:9701/c/2/B"
  words := "The relationships described in clauses (i), (ii), and (iii) of subparagraph (A) shall be determined as of July 20, 1992 , except that if, on July 20, 1992 , a signatory operator is no longer in business, the relationships shall be determined as of the time immediately before such operator ceased to be in business."
  message := "July 20, 1992 or immediately before cessation"
  sample := "credits-us-9701"
  replay := 13083
  basis := "按 1992-07-20 是否仍在营业选取当日或停业前一刻的关系，复用同一控制集团、煤业合营与有限合伙排除，并保留后来继受关系。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9701", "https://www.govinfo.gov/link/uscode/26/52"]
  lemma := "TaxLaw.ReviewFederal.business_cessation_changes_snapshot"
  rule := TaxLaw.ReviewFederal.minerRelationship

def «US:9704#18.0» : Site where
  address := ⟨"US:9704", 18, 0⟩
  digest := "4820899ea70117f3b0900581eb1b6ba5caad331b61e515f279279b7136099df3"
  locator := "US:9704/e/2/A"
  words := "Administrative costs for any plan year shall be allocated to premium accounts under paragraph (1) on the basis of expenditures (other than administrative costs) from such accounts during the preceding plan year."
  message := "Allocate by prior nonadministrative expenditures"
  sample := "credits-us-9704"
  replay := 13086
  basis := "按上一计划年度三个账户剔除行政费用后的开支比分摊本年行政成本，按健康、死亡、未分配顺序返回精确分数美分。分摊基础为零且有成本时提示缺项。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9704"]
  lemma := "TaxLaw.ReviewFederal.only_nonadministrative_spending_counts"
  rule := TaxLaw.ReviewFederal.premiumAllocation

def «US:9706#30.0» : Site where
  address := ⟨"US:9706", 30, 0⟩
  digest := "8e47d7c204cc54a0660bf9cafbebd752efca54bce458db462067b3259b0ecec3"
  locator := "US:9706/f/6"
  words := "Nothing in this section shall preclude the right of any person to bring a separate civil action against another person for responsibility for assigned premiums, notwithstanding any prior decision by the Commissioner."
  message := "Independent civil rights"
  sample := "credits-us-9706"
  replay := 13088
  basis := "针对他人另提民事诉讼主张已分摊保费责任时，专员先前决定不影响 §9706(f)(6) 保留的诉权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9706"]
  lemma := "TaxLaw.ReviewFederal.decision_cannot_extinguish_separate_action"
  rule := TaxLaw.ReviewFederal.premiumCivilSuit

def «US:9711#21.0» : Site where
  address := ⟨"US:9711", 21, 0⟩
  digest := "7dd244e97be77373c4556d0dd107b851dc6b7e0603b51d2b7c38b1dc4f6d312e"
  locator := "US:9711/e"
  words := "The existence, level, and duration of benefits provided to former employees of a last signatory operator (and their eligible beneficiaries) who are not otherwise covered by this chapter and who are (or were) covered by a coal wage agreement shall only be determined by, and shall be subject to, collective bargaining, lawful unilateral action, or other applicable law."
  message := "Level and duration protections"
  sample := "credits-us-9711"
  replay := 13090
  basis := "复用合并基金、雇主计划和 1992 年计划判定。煤业工资协议中的最后签约雇主前雇员及符合条件的受益人，若未受本章覆盖，福利内容和期限由谈判、合法单方行动或其他法律决定。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9711", "https://www.govinfo.gov/link/uscode/26/9703", "https://www.govinfo.gov/link/uscode/26/9712"]
  lemma := "TaxLaw.ReviewFederal.uncovered_former_employee"
  rule := TaxLaw.ReviewFederal.otherMinerBenefits

def «US:9721#0.0» : Site where
  address := ⟨"US:9721", 0, 0⟩
  digest := "dba52ca2d71687f6364585e961412f77668d2926ad5980996341d9349c9d5077"
  locator := "US:9721"
  words := "The provisions of section 4301 of the Employee Retirement Income Security Act of 1974 shall apply, in the same manner as any claim arising out of an obligation to pay withdrawal liability under subtitle E of title IV of such Act, to any claim—"
  message := "ERISA §4301 civil enforcement"
  sample := "credits-us-9721"
  replay := 13092
  basis := "依 ERISA §4301 核对 §9721 两类付款义务、当事人、并行管辖、PBGC 送达和雇主迟付。通常时效取诉因六年与知情三年的较晚日，欺诈隐瞒按发现日起六年。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9721", "https://www.govinfo.gov/link/uscode/29/1451", "https://www.govinfo.gov/link/uscode/29/1145", "https://www.govinfo.gov/link/uscode/30/1232"]
  lemma := "TaxLaw.ReviewFederal.late_discovery_changes_deadline"
  rule := TaxLaw.ReviewFederal.collectCoalPayments

def «US:9812#21.0» : Site where
  address := ⟨"US:9812", 21, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/A"
  words := "The Secretary, the Secretary of Health and Human Services, and the Secretary of Labor, in consultation with the Inspector General of the Department of Health and Human Services, the Inspector General of the Department of Labor, and the Inspector General of the Department of the Treasury, shall issue a compliance program guidance document to help improve compliance with this section, section 2726 of the Public Health Service Act, and section 712 of the Employee Retirement Income Security Act of 1974, as applicable. In carrying out this paragraph, the Secretaries may take into consideration the 2016 publication of the Department of Health and Human Services and the Department of Labor, entitled “Warning Signs - Plan or Policy Non-Quantitative Treatment Limitations (NQTLs) that Require Additional Analysis to Determine Mental Health Parity Compliance”."
  message := "Joint compliance guidance and de-identified examples"
  sample := "credits-us-9812"
  replay := 13101
  basis := "核对财政、卫生及劳工部门与各监察长的咨询和信息共享协议，并区分依法应努力取得的州协议。检查建议和内部控制，保留参考 2016 年材料的选择权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a", "https://www.dol.gov/agencies/ebsa/laws-and-regulations/laws/mental-health-parity/warning-signs-plan-or-policy-nqtls-that-require-additional-analysis-to-determine-mhpaea-compliance"]
  lemma := "TaxLaw.ReviewFederal.partial_federal_agreement_and_state_outreach"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#22.0» : Site where
  address := ⟨"US:9812", 22, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/i"
  words := "The compliance program guidance document required under this paragraph shall provide illustrative, de-identified examples (that do not disclose any protected health information or individually identifiable information) of previous findings of compliance and noncompliance with this section, section 2726 of the Public Health Service Act, or section 712 of the Employee Retirement Income Security Act of 1974, as applicable, based on investigations of violations of such sections, including—"
  message := "Joint compliance guidance and de-identified examples"
  sample := "credits-us-9812"
  replay := 13101
  basis := "逐例核对既往调查、去识别、信息披露和非定量待遇限制。须涵盖守法与违规、已发现的违法情形，并列医学手术及精神健康、物质使用两组批准标准。这里只校验材料是否具备。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a"]
  lemma := "TaxLaw.ReviewFederal.examples_require_privacy_and_both_comparators"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#23.0» : Site where
  address := ⟨"US:9812", 23, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/i/I"
  words := "examples illustrating requirements for information disclosures and nonquantitative treatment limitations; and"
  message := "Joint compliance guidance and de-identified examples"
  sample := "credits-us-9812"
  replay := 13101
  basis := "逐例核对既往调查、去识别、信息披露和非定量待遇限制。须涵盖守法与违规、已发现的违法情形，并列医学手术及精神健康、物质使用两组批准标准。这里只校验材料是否具备。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a"]
  lemma := "TaxLaw.ReviewFederal.examples_require_privacy_and_both_comparators"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#24.0» : Site where
  address := ⟨"US:9812", 24, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/i/II"
  words := "descriptions of the violations uncovered during the course of such investigations."
  message := "Joint compliance guidance and de-identified examples"
  sample := "credits-us-9812"
  replay := 13101
  basis := "逐例核对既往调查、去识别、信息披露和非定量待遇限制。须涵盖守法与违规、已发现的违法情形，并列医学手术及精神健康、物质使用两组批准标准。这里只校验材料是否具备。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a"]
  lemma := "TaxLaw.ReviewFederal.examples_require_privacy_and_both_comparators"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#25.0» : Site where
  address := ⟨"US:9812", 25, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/ii"
  words := "To the extent that any example described in clause (i) involves a finding of compliance or noncompliance with regard to any requirement for nonquantitative treatment limitations, the example shall provide sufficient detail to fully explain such finding, including a full description of the criteria involved for approving medical and surgical benefits and the criteria involved for approving mental health and substance use disorder benefits."
  message := "Joint compliance guidance and de-identified examples"
  sample := "credits-us-9812"
  replay := 13101
  basis := "逐例核对既往调查、去识别、信息披露和非定量待遇限制。须涵盖守法与违规、已发现的违法情形，并列医学手术及精神健康、物质使用两组批准标准。这里只校验材料是否具备。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a"]
  lemma := "TaxLaw.ReviewFederal.examples_require_privacy_and_both_comparators"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#26.0» : Site where
  address := ⟨"US:9812", 26, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/iii"
  words := "In developing and issuing the compliance program guidance document required under this paragraph, the Secretaries specified in subparagraph (A)—"
  message := "Information agreements, findings and recommendations"
  sample := "credits-us-9812"
  replay := 13101
  basis := "核对财政、卫生及劳工部门与各监察长的咨询和信息共享协议，并区分依法应努力取得的州协议。检查建议和内部控制，保留参考 2016 年材料的选择权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a", "https://www.dol.gov/agencies/ebsa/laws-and-regulations/laws/mental-health-parity/warning-signs-plan-or-policy-nqtls-that-require-additional-analysis-to-determine-mhpaea-compliance"]
  lemma := "TaxLaw.ReviewFederal.partial_federal_agreement_and_state_outreach"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#27.0» : Site where
  address := ⟨"US:9812", 27, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/iii/I"
  words := "shall enter into interagency agreements with the Inspector General of the Department of Health and Human Services, the Inspector General of the Department of Labor, and the Inspector General of the Department of the Treasury to share findings of compliance and noncompliance with this section, section 2726 of the Public Health Service Act, or section 712 of the Employee Retirement Income Security Act of 1974, as applicable; and"
  message := "Information agreements, findings and recommendations"
  sample := "credits-us-9812"
  replay := 13101
  basis := "核对财政、卫生及劳工部门与各监察长的咨询和信息共享协议，并区分依法应努力取得的州协议。检查建议和内部控制，保留参考 2016 年材料的选择权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a", "https://www.dol.gov/agencies/ebsa/laws-and-regulations/laws/mental-health-parity/warning-signs-plan-or-policy-nqtls-that-require-additional-analysis-to-determine-mhpaea-compliance"]
  lemma := "TaxLaw.ReviewFederal.partial_federal_agreement_and_state_outreach"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#28.0» : Site where
  address := ⟨"US:9812", 28, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/B/iii/II"
  words := "shall seek to enter into an agreement with a State to share information on findings of compliance and noncompliance with this section, section 2726 of the Public Health Service Act, or section 712 of the Employee Retirement Income Security Act of 1974, as applicable."
  message := "Information agreements, findings and recommendations"
  sample := "credits-us-9812"
  replay := 13101
  basis := "核对财政、卫生及劳工部门与各监察长的咨询和信息共享协议，并区分依法应努力取得的州协议。检查建议和内部控制，保留参考 2016 年材料的选择权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a", "https://www.dol.gov/agencies/ebsa/laws-and-regulations/laws/mental-health-parity/warning-signs-plan-or-policy-nqtls-that-require-additional-analysis-to-determine-mhpaea-compliance"]
  lemma := "TaxLaw.ReviewFederal.partial_federal_agreement_and_state_outreach"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9812#29.0» : Site where
  address := ⟨"US:9812", 29, 0⟩
  digest := "b3c5990106cccd64b67b3e4c7ebb3f1010d18feb6a6e60717bdbf07cbe34c2cc"
  locator := "US:9812/a/6/C"
  words := "The compliance program guidance document shall include recommendations to advance compliance with this section, section 2726 of the Public Health Service Act, or section 712 of the Employee Retirement Income Security Act of 1974, as applicable, and encourage the development and use of internal controls to monitor adherence to applicable statutes, regulations, and program requirements. Such internal controls may include illustrative examples of nonquantitative treatment limitations on mental health and substance use disorder benefits, which may fail to comply with this section, section 2726 of the Public Health Service Act, or section 712 of the Employee Retirement Income Security Act of 1974, as applicable, in relation to nonquantitative treatment limitations on medical and surgical benefits."
  message := "Information agreements, findings and recommendations"
  sample := "credits-us-9812"
  replay := 13101
  basis := "核对财政、卫生及劳工部门与各监察长的咨询和信息共享协议，并区分依法应努力取得的州协议。检查建议和内部控制，保留参考 2016 年材料的选择权。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9812", "https://www.govinfo.gov/link/uscode/42/300gg-26", "https://www.govinfo.gov/link/uscode/29/1185a", "https://www.dol.gov/agencies/ebsa/laws-and-regulations/laws/mental-health-parity/warning-signs-plan-or-policy-nqtls-that-require-additional-analysis-to-determine-mhpaea-compliance"]
  lemma := "TaxLaw.ReviewFederal.partial_federal_agreement_and_state_outreach"
  rule := TaxLaw.ReviewFederal.parityGuidance

def «US:9816#19.0» : Site where
  address := ⟨"US:9816", 19, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B"
  words := "Not later than July 1, 2021 , the Secretary, in consultation with the Secretary of Labor and the Secretary of Health and Human Services, shall establish through rulemaking—"
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "按初始规则制定日期、部门与 NAIC 磋商和议题核对 2021-07-01 的法定职责，并列明定期更新义务和可选的质量或设施调整。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6T.pdf", "https://www.govinfo.gov/link/uscode/42/254e"]
  lemma := "TaxLaw.ReviewFederal.adjustment_discretion"
  rule := TaxLaw.ReviewFederal.qpaMandate

def «US:9816#20.0» : Site where
  address := ⟨"US:9816", 20, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B/i"
  words := "the methodology the group health plan shall use to determine the qualifying payment amount, differentiating by large group market and small group market;"
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "普通群组输入 2019-01-31 同一项目、专业及设施类别中可独立计数的合同基准费率。逐层核对市场、地区和至少三笔费率，沿用 IRS 公布的 2025 年指数。合同能否计入、特殊计价方式及诉讼影响另核。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6T.pdf", "https://www.irs.gov/pub/irs-drop/n-25-12.pdf", "https://www.cms.gov/files/document/faqs-part-73.pdf"]
  lemma := "TaxLaw.ReviewFederal.third_rate_must_share_market"
  rule := TaxLaw.ReviewFederal.ordinaryQpa

def «US:9816#21.0» : Site where
  address := ⟨"US:9816", 21, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B/ii"
  words := "the information such plan or issuer, respectively, shall share with the nonparticipating provider or nonparticipating facility, as applicable, when making such a determination;"
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "按是否用 QPA、降低服务编码、应请求披露的计算方法、数据库与调整，列出 2025 年初付或拒付及后续告知义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6T.pdf", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6.pdf", "https://www.cms.gov/files/document/faqs-part-73.pdf"]
  lemma := "TaxLaw.ReviewFederal.downcoding_without_request"
  rule := TaxLaw.ReviewFederal.qpaDisclosure

def «US:9816#22.0» : Site where
  address := ⟨"US:9816", 22, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B/iii"
  words := "the geographic regions applied for purposes of this subparagraph, taking into account access to items and services in rural and underserved areas, including health professional shortage areas, as defined in section 332 of the Public Health Service Act; and"
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "普通群组输入 2019-01-31 同一项目、专业及设施类别中可独立计数的合同基准费率。逐层核对市场、地区和至少三笔费率，沿用 IRS 公布的 2025 年指数。合同能否计入、特殊计价方式及诉讼影响另核。航空救护以接载地从全州都会或非都会区域开始。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6T.pdf", "https://www.irs.gov/pub/irs-drop/n-25-12.pdf", "https://www.cms.gov/files/document/faqs-part-73.pdf", "https://www.govinfo.gov/link/uscode/42/254e"]
  lemma := "TaxLaw.ReviewFederal.no_metro_rural_pool"
  rule := TaxLaw.ReviewFederal.ordinaryQpa

def «US:9816#23.0» : Site where
  address := ⟨"US:9816", 23, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B/iv"
  words := "a process to receive complaints of violations of the requirements described in subclauses (I) and (II) of subparagraph (A)(i) by group health plans."
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "核对 QPA 投诉的 HHS 接收日期和节假日，计算第 60 个营业日，检查是否已告知收到投诉、权利义务及下一步。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.ecfr.gov/current/title-45/section-149.150", "https://www.cms.gov/medical-bill-rights/help/submit-a-complaint"]
  lemma := "TaxLaw.ReviewFederal.acknowledgment_needs_content"
  rule := TaxLaw.ReviewFederal.qpaComplaint

def «US:9816#24.0» : Site where
  address := ⟨"US:9816", 24, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/a/2/B"
  words := "Such rulemaking shall take into account payments that are made by such plan that are not on a fee-for-service basis. Such methodology may account for relevant payment adjustments that take into account quality or facility type (including higher acuity settings and the case-mix of various facility types) that are otherwise taken into account for purposes of determining payment amounts with respect to participating facilities. In carrying out clause (iii), the Secretary shall consult with the National Association of Insurance Commissioners to establish the geographic regions under such clause and shall periodically update such regions, as appropriate, taking into account the findings of the report submitted under section 109(a) of the No Surprises Act."
  message := "Regulated comparable rates, markets, disclosures and complaints"
  sample := "credits-us-9816"
  replay := 13102
  basis := "按初始规则制定日期、部门与 NAIC 磋商和议题核对 2021-07-01 的法定职责，并列明定期更新义务和可选的质量或设施调整。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816", "https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-6T.pdf", "https://www.govinfo.gov/link/uscode/42/254e"]
  lemma := "TaxLaw.ReviewFederal.adjustment_discretion"
  rule := TaxLaw.ReviewFederal.qpaMandate

def «US:9816#153.0» : Site where
  address := ⟨"US:9816", 153, 0⟩
  digest := "8d68a7944bb131b8eae76d60781e9bede3713b9b77798108ce5cff2abcbb9971"
  locator := "US:9816/c/5/E/iv"
  words := "The Secretary, jointly with the Secretary of Labor and the Secretary of the Health and Human Services, shall examine the impact of the application of clause (ii) and whether the application of such clause delays payment determinations or impacts early, alternative resolution of claims (such as through open negotiations), and shall submit to Congress, not later than 2 years after the date of implementation of such clause an interim report (and not later than 4 years after such date of implementation, a final report) on whether any group health plans or health insurance issuers offering group or individual health insurance coverage or types of such plans or coverage have a pattern or practice of routine denial, low payment, or down-coding of claims, or otherwise abuse the 90-day period described in such clause, including recommendations on ways to discourage such a pattern or practice."
  message := "Interim and final delay reports"
  sample := "credits-us-9816"
  replay := 13102
  basis := "从 90 日等候规定实施日起算二年中期及四年最终报告日，核对实际送交时间。列明联合调查、国会报告及建议的法定义务。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9816"]
  lemma := "TaxLaw.ReviewFederal.impact_report_anniversaries"
  rule := TaxLaw.ReviewFederal.idrImpact

def «US:9817#10.0» : Site where
  address := ⟨"US:9817", 10, 0⟩
  digest := "4ae51c599e9629e59fd1d67c4f1e0e924b5f39c55fd170cfbdc931300433b994"
  locator := "US:9817/b/2/C"
  words := "A nonparticipating provider may not, with respect to an item or service furnished by such provider, submit a notification under paragraph (1)(B) if such provider is exempt from the requirement under subsection (a) of section 2799B–2 of the Public Health Service Act with respect to such item or service pursuant to subsection (b) of such section."
  message := "Provider initiation restrictions"
  sample := "credits-us-9817"
  replay := 13103
  basis := "核对被援引的机构内非急诊服务豁免，按州法、服务性质、72 小时或当日三小时门槛和书面同意判断本项是否禁止发出 IDR 通知。航空救护无此豁免，其他 IDR 门槛仍单独适用。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9817", "https://www.govinfo.gov/link/uscode/42/300gg-132", "https://www.govinfo.gov/link/uscode/42/300gg-135", "https://www.govinfo.gov/content/pkg/CFR-2025-title45-vol2/pdf/CFR-2025-title45-vol2-sec149-420.pdf", "https://www.cms.gov/files/document/nsa-notice-and-consent-guidelines.pdf"]
  lemma := "TaxLaw.ReviewFederal.flight_cannot_waive"
  rule := TaxLaw.ReviewFederal.idrNoticeBar

def «US:9820#17.0» : Site where
  address := ⟨"US:9820", 17, 0⟩
  digest := "8b690b3be5a0d0150428b344a41d5e81103fc97fa4f61422c0872f2e159ee376"
  locator := "US:9820/a/7"
  words := "Nothing in this section shall be construed to preempt any provision of State law relating to health care provider directories."
  message := "Applicable state safeguards"
  sample := "credits-us-9820"
  replay := 13105
  basis := "若州法针对医疗服务提供者目录，§9820 不得解释为排除该州法。并行保留本条对误导目录的联邦费用分担限制。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9820"]
  lemma := "TaxLaw.ReviewFederal.federal_limit_independent_of_state_savings"
  rule := TaxLaw.ReviewFederal.preserveStateDirectoryLaw

def «US:9825#3.0» : Site where
  address := ⟨"US:9825", 3, 0⟩
  digest := "5e051ac8479a0f04b1755ee56a6f198044dce18d5c143a1a797f69fddd0154a5"
  locator := "US:9825/a/3"
  words := "Each State in which the plan is offered."
  message := "List states"
  sample := "credits-us-9825"
  replay := 13109
  basis := "按原计划申报范围和年度周期计算次年 6 月 1 日截止日，将上一计划年度有提供计划的各州去重与实际名单比较，逐州列出漏报。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9825"]
  lemma := "TaxLaw.ReviewFederal.every_state_once"
  rule := TaxLaw.ReviewFederal.planStates

def «US:9826#18.0» : Site where
  address := ⟨"US:9826", 18, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/i/VI/bb/BB"
  words := "participants and beneficiaries for whom a claim for such drug was filed through the applicable dispensing channel;"
  message := "Per-drug population and quantities"
  sample := "credits-us-9826"
  replay := 13110
  basis := "沿用 §9826 的计划年度、合同日期、雇主或计划规模及年度选择门槛。自 2028-08-03 起，按产品、渠道对提交申领的人数去重，逐笔列实际配发数量、供应天数及分配返还款后的计划净价。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy false

def «US:9826#19.0» : Site where
  address := ⟨"US:9826", 19, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/i/VI/bb/CC"
  words := "dosage units and dosage units per fill of such drug; and"
  message := "Per-drug population and quantities"
  sample := "credits-us-9826"
  replay := 13110
  basis := "沿用 §9826 的计划年度、合同日期、雇主或计划规模及年度选择门槛。自 2028-08-03 起，按产品、渠道对提交申领的人数去重，逐笔列实际配发数量、供应天数及分配返还款后的计划净价。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy false

def «US:9826#20.0» : Site where
  address := ⟨"US:9826", 20, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/i/VI/bb/DD"
  words := "days supply of such drug per fill;"
  message := "Per-drug population and quantities"
  sample := "credits-us-9826"
  replay := 13110
  basis := "沿用 §9826 的计划年度、合同日期、雇主或计划规模及年度选择门槛。自 2028-08-03 起，按产品、渠道对提交申领的人数去重，逐笔列实际配发数量、供应天数及分配返还款后的计划净价。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy false

def «US:9826#21.0» : Site where
  address := ⟨"US:9826", 21, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/i/VII"
  words := "the net price per course of treatment or single fill, such as a 30-day supply or 90-day supply to the plan after rebates, fees, alternative discounts, or other remuneration received from applicable entities;"
  message := "Per-drug population and quantities"
  sample := "credits-us-9826"
  replay := 13110
  basis := "沿用 §9826 的计划年度、合同日期、雇主或计划规模及年度选择门槛。自 2028-08-03 起，按产品、渠道对提交申领的人数去重，逐笔列实际配发数量、供应天数及分配返还款后的计划净价。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy false

def «US:9826#29.0» : Site where
  address := ⟨"US:9826", 29, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/ii"
  words := "a list of each therapeutic class (as defined by the Secretary) for which a claim was filed under the group health plan during the reporting period, and, with respect to each such therapeutic class—"
  message := "Class spending, supplies, patients and formulary controls"
  sample := "credits-us-9826"
  replay := 13110
  basis := "合同生效及详报条件沿用原规则。按主管机关口径输入当期每一申领的治疗分类，将各类产品代码、目录层次及使用控制逐一去重列报。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.renewal_before_effective_date"
  rule := TaxLaw.ReviewFederal.reportPharmacy true

def «US:9826#35.0» : Site where
  address := ⟨"US:9826", 35, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/ii/IV"
  words := "the average net spending per 30-day supply and per 90-day supply by the plan and its participants and beneficiaries, among all drugs within the therapeutic class for which a claim was filed during the reporting period;"
  message := "Class spending, supplies, patients and formulary controls"
  sample := "credits-us-9826"
  replay := 13110
  basis := "按申领的治疗分类和产品代码汇总，每类实际领药人数去重。对恰好 30 日和 90 日供应给出以美分计的计划、个人、合计平均净支出分数。其他天数的折算口径需查实施规则。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy true

def «US:9826#36.0» : Site where
  address := ⟨"US:9826", 36, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/ii/V"
  words := "the number of participants and beneficiaries who filled a prescription for a drug in such class, including the National Drug Code for each such drug;"
  message := "Class spending, supplies, patients and formulary controls"
  sample := "credits-us-9826"
  replay := 13110
  basis := "按申领的治疗分类和产品代码汇总，每类实际领药人数去重。对恰好 30 日和 90 日供应给出以美分计的计划、个人、合计平均净支出分数。其他天数的折算口径需查实施规则。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.refills_and_unfilled_claims"
  rule := TaxLaw.ReviewFederal.reportPharmacy true

def «US:9826#37.0» : Site where
  address := ⟨"US:9826", 37, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/b/2/A/ii/VI"
  words := "if applicable, a description of the formulary tiers and utilization mechanisms (such as prior authorization or step therapy) employed for drugs in that class; and"
  message := "Class spending, supplies, patients and formulary controls"
  sample := "credits-us-9826"
  replay := 13110
  basis := "合同生效及详报条件沿用原规则。按主管机关口径输入当期每一申领的治疗分类，将各类产品代码、目录层次及使用控制逐一去重列报。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.renewal_before_effective_date"
  rule := TaxLaw.ReviewFederal.reportPharmacy true

def «US:9826#95.0» : Site where
  address := ⟨"US:9826", 95, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/e/7"
  words := "The term “remuneration” has the meaning given such term by the Secretary, through rulemaking, which shall be reevaluated by the Secretary every 5 years."
  message := "Regulatory remuneration definition"
  sample := "credits-us-9826"
  replay := 13110
  basis := "财政部须通过制定规则定义报酬，定义公布或上次复评满五年再评。输入日期为假设，具体定义取决于实施规则。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/app/details/PLAW-119publ75"]
  lemma := "TaxLaw.ReviewFederal.remuneration_clock"
  rule := TaxLaw.ReviewFederal.remunerationReview

def «US:9826#98.0» : Site where
  address := ⟨"US:9826", 98, 0⟩
  digest := "9ca00d87194bfcf1256c7d0b4a76c1aa3599b7c7d31c2c68852b282162816ca4"
  locator := "US:9826/e/10"
  words := "The term “wholesale acquisition cost” has the meaning given such term in section 1847A(c)(6)(B) of the Social Security Act ( 42 U.S.C. 1395w–3a(c)(6)(B) )."
  message := "Wholesale acquisition cost"
  sample := "credits-us-9826"
  replay := 13110
  basis := "对同产品及计价单位，找出配发日可得的最近月份美国批发或直接购买制造商公布标价，剔除提前付款等折扣和返还款，同月多值明确报冲突。"
  sources := ["https://www.govinfo.gov/link/uscode/26/9826", "https://www.govinfo.gov/link/uscode/42/1395w-3a"]
  lemma := "TaxLaw.ReviewFederal.list_price_precedes_discounts"
  rule := TaxLaw.ReviewFederal.wholesalePrice

private def group0 : List Site := [
  «CA:10753.2@RTC10753.2.200421132#3.0»,
  «CA:11502@RTC11502.1996872148#0.3»,
  «CA:11534@RTC11534.20107218#0.2»,
  «CA:11555@RTC11555.1996108741#0.8»,
  «CA:11657@RTC11657.2000105221.7#3.1»,
  «CA:11657@RTC11657.2000105221.7#6.1»,
  «CA:11657@RTC11657.2000105221.7#8.1»,
  «CA:13220@RTC13220.199311423#7.0»,
  «CA:17138.7@RTC17138.7.20251121#9.2»,
  «CA:17158.3@RTC17158.3.2022312#3.2»,
  «CA:17250@RTC17250.202623612#5.1»,
  «CA:17302@RTC17302.202623623#0.6»,
  «CA:17509.5@RTC17509.5.2026856#1.2»,
  «CA:18748@RTC18748.202410004#3.1»,
  «CA:18871@RTC18871.20031701#5.2»,
  «CA:18898@RTC18898.2021965#6.1»,
  «CA:18898@RTC18898.2021965#8.1»,
  «CA:18900.4@RTC18900.4.20125334#4.1»,
  «CA:19006@RTC19006.201650107#7.1»,
  «CA:19045@RTC19045.199993112#1.1»,
  «CA:19046@RTC19046.19933126#0.1»,
  «CA:19136.1@RTC19136.1.2009154#9.4»,
  «CA:19166@RTC19166.20101447#0.3»,
  «CA:19194@RTC19194.2011296280#8.1»,
  «CA:19225@RTC19225.19993481#1.2»,
  «CA:19226@RTC19226.199993121#11.3»,
  «CA:19232@RTC19232.1998931448#0.3»,
  «CA:19233@RTC19233.1998931449#0.3»,
  «CA:19442@RTC19442.20073091#9.2»,
  «CA:195.130@RTC195.130.20083865#0.5»,
  «CA:195.133@RTC195.133.20083868#0.5»,
  «CA:19582.5@RTC19582.5.20048441#0.2»,
  «CA:19718@RTC19718.19933126#4.1»,
  «CA:19853@RTC19853.20232772#0.2»,
  «CA:19854@RTC19854.20235511#12.1»,
  «CA:20622@RTC20622.201539114#0.4»,
  «CA:20630@RTC20630.201738727#3.1»,
  «CA:20639.8@RTC20639.8.201889615#0.4»,
  «CA:20640.6@RTC20640.6.201539131#1.1»,
  «CA:20640.8@RTC20640.8.201539133#0.4»,
  «CA:21019@RTC21019.199760016#1.1»,
  «CA:23332.5@RTC23332.5.199760570#0.0»,
  «CA:24308.3@RTC24308.3.2022318#3.2»,
  «CA:24309.1@RTC24309.1.20228413#9.3»,
  «CA:24309.2@RTC24309.2.20251122#8.2»,
  «CA:24949.5@RTC24949.5.20101478#3.1»,
  «CA:287@RTC287.20255494#0.1»,
  «CA:30146@RTC30146.19591040#0.3»]

private def group1 : List Site := [
  «CA:30185@RTC30185.20162574#0.3»,
  «CA:30225@RTC30225.202449938#0.1»,
  «CA:30264@RTC30264.19591040#0.6»,
  «CA:30322@RTC30322.198060054#0.2»,
  «CA:30342@RTC30342.1996872154#0.3»,
  «CA:30458.9@RTC30458.9.2000105229#3.1»,
  «CA:30458.9@RTC30458.9.2000105229#8.1»,
  «CA:32106@RTC32106.19551842#0.3»,
  «CA:32305@RTC32305.1967881#0.6»,
  «CA:32363@RTC32363.198060059#0.2»,
  «CA:32366@RTC32366.1996872156#0.3»,
  «CA:32469@RTC32469.2000105237#3.1»,
  «CA:32469@RTC32469.2000105237#8.1»,
  «CA:38425@RTC38425.202449959#0.1»,
  «CA:38446@RTC38446.1976176#0.6»,
  «CA:38532@RTC38532.198060062.4#0.2»,
  «CA:38542@RTC38542.1996872158#0.3»,
  «CA:38708@RTC38708.2000105239.5#3.1»,
  «CA:38708@RTC38708.2000105239.5#6.1»,
  «CA:38708@RTC38708.2000105239.5#8.1»,
  «CA:40085@RTC40085.202449969#0.1»,
  «CA:40096@RTC40096.1993589163#0.6»,
  «CA:40158@RTC40158.1982158928#0.2»,
  «CA:40161@RTC40161.1996872159#0.3»,
  «CA:40162@RTC40162.1996872160#0.3»,
  «CA:40209@RTC40209.2000105247#3.1»,
  «CA:40209@RTC40209.2000105247#8.1»,
  «CA:41084@RTC41084.202449975#0.1»,
  «CA:41090@RTC41090.202143292#0.6»,
  «CA:41124.1@RTC41124.1.2021432121#0.2»,
  «CA:41125@RTC41125.2021432122#0.3»,
  «CA:41126@RTC41126.2021432123#0.3»,
  «CA:41169@RTC41169.2021432147#3.1»,
  «CA:41169@RTC41169.2021432147#8.1»,
  «CA:43152.7@RTC43152.7.20247251#2.2»,
  «CA:43306@RTC43306.198249634#0.6»,
  «CA:43413@RTC43413.19817563#0.2»,
  «CA:43422@RTC43422.1996872164#0.3»,
  «CA:43520@RTC43520.2000105263#3.1»,
  «CA:43520@RTC43520.2000105263#8.1»,
  «CA:45153@RTC45153.2001159186#2.3»,
  «CA:45306@RTC45306.198713196#0.6»,
  «CA:45451@RTC45451.2006538633#0.2»,
  «CA:45501@RTC45501.1996872165#0.3»,
  «CA:45502@RTC45502.1996872166#0.3»,
  «CA:45865@RTC45865.2000105271#3.1»,
  «CA:45865@RTC45865.2000105271#8.1»,
  «CA:46252@RTC46252.19913006#0.4»]

private def group2 : List Site := [
  «CA:46255@RTC46255.2024499100#0.1»,
  «CA:46356@RTC46356.19913006#0.6»,
  «CA:46421@RTC46421.19913006#0.2»,
  «CA:46431@RTC46431.1996872167#0.3»,
  «CA:46432@RTC46432.1996872168#0.3»,
  «CA:46620@RTC46620.2000105279#3.1»,
  «CA:46620@RTC46620.2000105279#8.1»,
  «CA:46628@RTC46628.202247489#19.2»,
  «CA:50119@RTC50119.1990136655#0.6»,
  «CA:50123@RTC50123.1990136660#0.2»,
  «CA:50125@RTC50125.1996872169#0.3»,
  «CA:50126@RTC50126.1996872170#0.3»,
  «CA:50156.9@RTC50156.9.2000105287#3.1»,
  «CA:50156.9@RTC50156.9.2000105287#8.1»,
  «CA:55086@RTC55086.19924071#0.6»,
  «CA:55141@RTC55141.19924071#0.2»,
  «CA:55161@RTC55161.2022474102#0.3»,
  «CA:55162@RTC55162.2022474103#0.3»,
  «CA:55205@RTC55205.2022474104#1.1»,
  «CA:55330@RTC55330.2000105295#3.1»,
  «CA:55330@RTC55330.2000105295#8.1»,
  «CA:5831@RTC5831.200277541#0.3»,
  «CA:5831@RTC5831.200277541#1.1»,
  «CA:5831@RTC5831.200277541#2.1»,
  «CA:60304@RTC60304.199491217#0.1»,
  «CA:60355@RTC60355.199491217#0.6»,
  «CA:60445@RTC60445.199491217#0.2»,
  «CA:60452@RTC60452.1996872174#0.3»,
  «CA:60630@RTC60630.20001052103#3.1»,
  «CA:60630@RTC60630.20001052103#8.1»,
  «CA:60701@RTC60701.199491217#5.2»,
  «CA:61000@RTC61000.20193842#21.0»,
  «CA:61000@RTC61000.20193842#22.0»,
  «CA:61005@RTC61005.20193842#6.0»,
  «CA:61005@RTC61005.20193842#7.0»,
  «CA:61005@RTC61005.20193842#8.0»,
  «CA:61005@RTC61005.20193842#9.0»,
  «CA:61005@RTC61005.20193842#10.0»,
  «CA:61005@RTC61005.20193842#11.0»,
  «CA:61023@RTC61023.20193842#4.0»,
  «CA:6248@RTC6248.202610362#12.2»,
  «CA:6565@RTC6565.194136#0.6»,
  «CA:6757@RTC6757.19949037#0.2»,
  «CA:6776@RTC6776.1998931446#0.7»,
  «CA:6777@RTC6777.1998931447#0.3»,
  «CA:7204.2@RTC7204.2.19928025#50.1»,
  «CA:7277@RTC7277.199310602#10.2»,
  «CA:7713@RTC7713.2000105312#0.6»]

private def group3 : List Site := [
  «CA:7872@RTC7872.198060023#0.2»,
  «CA:7882@RTC7882.1996872143#0.3»,
  «CA:7883@RTC7883.1996872144#0.3»,
  «CA:8269@RTC8269.2000105211#3.1»,
  «CA:8269@RTC8269.2000105211#8.1»,
  «CA:8651.7@RTC8651.7.20201175#2.5»,
  «CA:8805@RTC8805.202449926#0.1»,
  «CA:8854@RTC8854.19547#0.6»,
  «CA:8996@RTC8996.198060028#0.2»,
  «CA:9002@RTC9002.1996872146#0.3»,
  «CA:9269@RTC9269.2000105219#3.1»,
  «CA:9269@RTC9269.2000105219#8.1»,
  «CA:97.71@RTC97.71.20046107#3.1»,
  «US:1037#1.0»,
  «US:139L#28.1»,
  «US:1446#9.0»,
  «US:1446#10.0»,
  «US:1446#11.0»,
  «US:1446#26.0»,
  «US:1446#27.0»,
  «US:1446#28.0»,
  «US:1446#29.0»,
  «US:1446#30.0»,
  «US:1446#31.0»,
  «US:148#118.0»,
  «US:2031#5.2»,
  «US:3131#59.0»,
  «US:3132#50.0»,
  «US:3134#36.0»,
  «US:3134#58.0»,
  «US:3134#73.0»,
  «US:3134#76.0»,
  «US:35#102.0»,
  «US:401#448.1»,
  «US:401#663.1»,
  «US:4052#31.0»,
  «US:4064#15.0»,
  «US:4064#20.0»,
  «US:4082#28.0»,
  «US:4082#29.0»,
  «US:4216#43.0»,
  «US:4216#44.0»,
  «US:4216#45.0»,
  «US:4216#46.0»,
  «US:4222#3.0»,
  «US:4222#10.0»,
  «US:4261#29.0»,
  «US:4262#19.0»]

private def group4 : List Site := [
  «US:4263#4.0»,
  «US:4263#5.0»,
  «US:4272#5.0»,
  «US:4375#6.0»,
  «US:4375#9.0»,
  «US:4376#21.0»,
  «US:4462#39.0»,
  «US:4462#40.0»,
  «US:4462#41.0»,
  «US:4462#43.0»,
  «US:4482#6.0»,
  «US:4483#3.1»,
  «US:4483#4.1»,
  «US:4483#5.1»,
  «US:4483#6.1»,
  «US:4484#0.0»,
  «US:4501#30.0»,
  «US:4501#31.0»,
  «US:4501#32.0»,
  «US:4501#33.0»,
  «US:4612#1.0»,
  «US:4612#3.0»,
  «US:4612#4.0»,
  «US:4612#5.0»,
  «US:4612#6.0»,
  «US:4672#10.0»,
  «US:4940#36.0»,
  «US:4943#49.1»,
  «US:4947#6.0»,
  «US:4951#37.0»,
  «US:4958#23.0»,
  «US:4965#37.0»,
  «US:4968#29.0»,
  «US:4971#53.0»,
  «US:4972#22.0»,
  «US:4975#127.0»,
  «US:4975#283.0»,
  «US:4975#284.0»,
  «US:4976#12.0»,
  «US:4979A#18.0»,
  «US:4979A#19.0»,
  «US:4980#48.0»,
  «US:4980#49.0»,
  «US:4980#50.0»,
  «US:4980#62.0»,
  «US:4980#63.0»,
  «US:4980#64.0»,
  «US:4980#73.0»]

private def group5 : List Site := [
  «US:4980#78.0»,
  «US:4980B#24.0»,
  «US:4980B#138.0»,
  «US:4980C#21.0»,
  «US:4980D#21.0»,
  «US:4980E#15.0»,
  «US:4980F#8.0»,
  «US:4980G#2.0»,
  «US:4980H#33.0»,
  «US:4985#34.0»,
  «US:5000A#8.0»,
  «US:5000A#61.0»,
  «US:5000A#87.0»,
  «US:5000D#5.0»,
  «US:5000D#6.0»,
  «US:5000D#8.0»,
  «US:5000D#9.0»,
  «US:5000D#35.0»,
  «US:5000D#38.0»,
  «US:5002#26.0»,
  «US:5002#27.0»,
  «US:5002#28.0»,
  «US:5002#29.0»,
  «US:5002#30.0»,
  «US:5003#0.0»,
  «US:5003#1.0»,
  «US:5003#2.0»,
  «US:5003#3.0»,
  «US:5003#4.0»,
  «US:5003#5.0»,
  «US:5003#6.0»,
  «US:5003#7.0»,
  «US:5003#8.0»,
  «US:5003#9.0»,
  «US:5003#10.0»,
  «US:5003#11.0»,
  «US:5003#12.0»,
  «US:5003#13.0»,
  «US:5003#14.0»,
  «US:5003#15.0»,
  «US:5003#16.0»,
  «US:5005#8.0»,
  «US:5005#9.0»,
  «US:5005#10.0»,
  «US:5005#11.0»,
  «US:5005#12.0»,
  «US:5005#13.0»,
  «US:5006#8.0»]

private def group6 : List Site := [
  «US:5007#2.0»,
  «US:5007#3.0»,
  «US:5007#4.0»,
  «US:501#85.0»,
  «US:501#86.0»,
  «US:5010#8.0»,
  «US:504#6.0»,
  «US:5041#45.0»,
  «US:5041#47.0»,
  «US:5042#8.0»,
  «US:5042#9.0»,
  «US:5042#10.0»,
  «US:505#14.0»,
  «US:505#15.0»,
  «US:5051#7.0»,
  «US:5051#8.0»,
  «US:5064#13.0»,
  «US:507#10.0»,
  «US:507#31.0»,
  «US:507#33.0»,
  «US:509#6.0»,
  «US:5101#2.0»,
  «US:5101#3.0»,
  «US:5121#8.0»,
  «US:5121#9.0»,
  «US:5121#10.0»,
  «US:5122#7.0»,
  «US:5131#1.0»,
  «US:514#107.0»,
  «US:5171#8.0»,
  «US:5171#9.0»,
  «US:5177#1.0»,
  «US:5177#2.0»,
  «US:5178#2.0»,
  «US:5178#12.0»,
  «US:5178#13.0»,
  «US:5178#14.0»,
  «US:5178#15.0»,
  «US:5179#1.0»,
  «US:5179#2.0»,
  «US:5180#1.0»,
  «US:5203#4.0»,
  «US:5206#5.0»,
  «US:5206#6.0»,
  «US:5206#7.0»,
  «US:5206#8.0»,
  «US:5207#20.0»,
  «US:5214#22.0»]

private def group7 : List Site := [
  «US:5214#23.0»,
  «US:5214#24.0»,
  «US:5214#25.0»,
  «US:5214#26.0»,
  «US:5214#27.0»,
  «US:5214#28.0»,
  «US:5214#29.0»,
  «US:5271#24.0»,
  «US:5273#5.0»,
  «US:5273#6.0»,
  «US:5273#7.0»,
  «US:5291#1.0»,
  «US:5291#2.0»,
  «US:5291#3.0»,
  «US:5301#12.0»,
  «US:5382#22.0»,
  «US:5402#1.0»,
  «US:5403#0.0»,
  «US:5403#1.0»,
  «US:5403#2.0»,
  «US:5604#9.0»,
  «US:5684#2.0»,
  «US:5684#3.0»,
  «US:5684#4.0»,
  «US:5684#5.0»,
  «US:5684#6.0»,
  «US:5684#7.0»,
  «US:5686#1.0»,
  «US:5702#22.0»,
  «US:5703#16.0»,
  «US:5731#7.0»,
  «US:5732#2.0»,
  «US:5761#14.0»,
  «US:5891#19.0»,
  «US:5891#20.0»,
  «US:6038A#25.0»,
  «US:6038A#26.0»,
  «US:6038A#27.0»,
  «US:6038D#22.0»,
  «US:6038D#23.0»,
  «US:6039K#30.0»,
  «US:6039K#31.0»,
  «US:6039L#5.0»,
  «US:6040#0.0»,
  «US:6057#22.0»,
  «US:6103#536.0»,
  «US:6105#16.0»,
  «US:6110#99.0»]

private def group8 : List Site := [
  «US:6159#24.0»,
  «US:6161#9.0»,
  «US:6161#10.0»,
  «US:6161#11.0»,
  «US:6163#2.0»,
  «US:6166#114.0»,
  «US:6166#115.0»,
  «US:6166#116.0»,
  «US:6166#117.0»,
  «US:6167#16.0»,
  «US:6167#21.0»,
  «US:6167#22.0»,
  «US:617#24.0»,
  «US:6207#0.0»,
  «US:6214#4.0»,
  «US:6215#2.0»,
  «US:6215#3.0»,
  «US:6215#4.0»,
  «US:6215#5.0»,
  «US:6215#6.0»,
  «US:6216#0.0»,
  «US:6304#10.0»,
  «US:6305#6.0»,
  «US:6306#51.0»,
  «US:6306#52.0»,
  «US:6307#7.0»,
  «US:6307#8.0»,
  «US:6314#2.0»,
  «US:6314#3.0»,
  «US:6320#15.0»,
  «US:6327#0.0»,
  «US:6330#25.0»,
  «US:6330#26.0»,
  «US:6330#27.0»,
  «US:6330#28.0»,
  «US:6331#67.0»,
  «US:6344#0.0»,
  «US:6402#67.0»,
  «US:6422#0.0»,
  «US:6501#10.0»,
  «US:6501#66.0»,
  «US:6503#34.0»,
  «US:6503#35.0»,
  «US:6503#36.0»,
  «US:6503#37.0»,
  «US:6503#38.0»,
  «US:6503#39.0»,
  «US:6504#1.0»]

private def group9 : List Site := [
  «US:6504#2.0»,
  «US:6504#3.0»,
  «US:6504#4.0»,
  «US:6504#5.0»,
  «US:6504#6.0»,
  «US:6504#7.0»,
  «US:6504#8.0»,
  «US:6504#9.0»,
  «US:6504#10.0»,
  «US:6511#43.0»,
  «US:6511#44.0»,
  «US:6511#45.0»,
  «US:6511#46.0»,
  «US:6511#47.0»,
  «US:6511#48.0»,
  «US:6511#49.0»,
  «US:6512#18.0»,
  «US:6512#19.0»,
  «US:6515#1.0»,
  «US:6515#2.0»,
  «US:6515#3.0»,
  «US:6515#4.0»,
  «US:6515#5.0»,
  «US:6521#5.0»,
  «US:6531#9.1»,
  «US:6533#0.0»,
  «US:6533#1.0»,
  «US:6533#2.0»,
  «US:66#14.4»,
  «US:6601#36.0»,
  «US:6611#6.0»,
  «US:6611#30.0»,
  «US:6611#31.0»,
  «US:6611#32.0»,
  «US:6611#33.0»,
  «US:6611#34.0»,
  «US:6611#35.0»,
  «US:6611#36.0»,
  «US:6612#0.0»,
  «US:6612#1.0»,
  «US:6612#2.0»,
  «US:6621#11.0»,
  «US:6652#50.0»,
  «US:6656#17.0»,
  «US:6659#3.0»,
  «US:6659#4.0»,
  «US:668#1.1»,
  «US:6689#3.0»]

private def group10 : List Site := [
  «US:6694#20.0»,
  «US:6695B#15.0»,
  «US:6696#2.0»,
  «US:6702#21.0»,
  «US:6710#1.0»,
  «US:6711#12.0»,
  «US:6713#8.0»,
  «US:6715#12.0»,
  «US:6718#2.0»,
  «US:6719#4.0»,
  «US:6721#24.0»,
  «US:6721#30.0»,
  «US:6722#24.0»,
  «US:6725#4.0»,
  «US:6803#1.0»,
  «US:6808#0.0»,
  «US:6808#1.0»,
  «US:6851#10.0»,
  «US:6851#11.0»,
  «US:6852#7.0»,
  «US:6861#7.0»,
  «US:6861#8.0»,
  «US:6862#1.0»,
  «US:6873#1.0»,
  «US:6873#2.0»,
  «US:6901#20.0»,
  «US:7001#1.0»,
  «US:7012#0.0»,
  «US:7103#0.0»,
  «US:7122#14.0»,
  «US:7122#15.0»,
  «US:7122#16.0»,
  «US:7213#8.0»,
  «US:7213#9.0»,
  «US:7213A#7.0»,
  «US:7214#12.0»,
  «US:7272#1.0»,
  «US:7323#2.1»,
  «US:7324#7.0»,
  «US:7328#0.0»,
  «US:7345#24.0»,
  «US:7402#5.0»,
  «US:7409#10.0»,
  «US:7410#0.0»,
  «US:7422#20.0»,
  «US:7422#21.0»,
  «US:7422#22.0»,
  «US:7422#23.0»]

private def group11 : List Site := [
  «US:7423#0.0»,
  «US:7426#27.0»,
  «US:7426#28.0»,
  «US:7426#29.0»,
  «US:7429#4.0»,
  «US:7429#5.0»,
  «US:7429#6.0»,
  «US:7429#22.0»,
  «US:7429#23.0»,
  «US:7430#10.0»,
  «US:7430#35.0»,
  «US:7430#55.0»,
  «US:7430#56.0»,
  «US:7431#19.0»,
  «US:7432#4.0»,
  «US:7432#8.0»,
  «US:7433#4.0»,
  «US:7434#10.0»,
  «US:7435#5.0»,
  «US:7436#9.0»,
  «US:7436#10.0»,
  «US:7436#11.0»,
  «US:7436#12.0»,
  «US:7437#0.0»,
  «US:7443#3.0»,
  «US:7447#21.0»,
  «US:7447#42.0»,
  «US:7447A#22.0»,
  «US:7448#22.1»,
  «US:7448#23.0»,
  «US:7448#45.0»,
  «US:7448#77.0»,
  «US:7448#82.0»,
  «US:7456#8.0»,
  «US:7459#6.0»,
  «US:7465#0.0»,
  «US:7466#0.0»,
  «US:7466#1.0»,
  «US:7471#4.0»,
  «US:7471#18.0»,
  «US:7471#19.0»,
  «US:7471#20.0»,
  «US:7476#14.0»,
  «US:7481#15.0»,
  «US:7482#19.0»,
  «US:7482#20.0»,
  «US:7482#21.0»,
  «US:7485#5.0»]

private def group12 : List Site := [
  «US:7485#6.0»,
  «US:7487#1.0»,
  «US:7501#1.0»,
  «US:7518#80.0»,
  «US:7518#84.0»,
  «US:7519#48.0»,
  «US:7526#18.0»,
  «US:7526#19.0»,
  «US:7526#20.0»,
  «US:7527A#12.0»,
  «US:7527A#13.0»,
  «US:7527A#23.0»,
  «US:7527A#37.0»,
  «US:7530#43.0»,
  «US:7601#1.0»,
  «US:7604#2.0»,
  «US:7604#3.0»,
  «US:7605#2.0»,
  «US:7606#2.0»,
  «US:7608#5.0»,
  «US:7608#6.0»,
  «US:7608#7.0»,
  «US:7608#8.0»,
  «US:7608#9.0»,
  «US:7608#13.0»,
  «US:7608#14.0»,
  «US:7608#15.0»,
  «US:7608#16.0»,
  «US:7608#17.0»,
  «US:7608#34.0»,
  «US:7608#35.0»,
  «US:7608#40.0»,
  «US:7609#2.0»,
  «US:7609#18.0»,
  «US:7609#38.0»,
  «US:7610#6.0»,
  «US:7611#59.0»,
  «US:7612#19.0»,
  «US:7613#1.0»,
  «US:7623#26.0»,
  «US:7623#27.0»,
  «US:7623#28.0»,
  «US:7623#29.0»,
  «US:7623#30.0»,
  «US:7652#1.0»,
  «US:7654#8.0»,
  «US:7655#1.0»,
  «US:7701#431.0»]

private def group13 : List Site := [
  «US:7702A#21.0»,
  «US:7702A#37.0»,
  «US:7702B#100.0»,
  «US:7702B#101.0»,
  «US:7702B#102.0»,
  «US:7702B#103.0»,
  «US:7705#38.0»,
  «US:7705#39.0»,
  «US:7802#24.0»,
  «US:7802#25.0»,
  «US:7802#26.0»,
  «US:7802#27.0»,
  «US:7802#28.0»,
  «US:7802#29.0»,
  «US:7802#30.0»,
  «US:7805#11.0»,
  «US:7805#12.0»,
  «US:7872#92.0»,
  «US:7872#93.0»,
  «US:7872#94.0»,
  «US:7874#14.0»,
  «US:7874#21.0»,
  «US:7874#22.0»,
  «US:7874#23.0»,
  «US:7874#45.0»,
  «US:7874#51.0»,
  «US:7874#52.0»,
  «US:7874#53.0»,
  «US:8021#0.0»,
  «US:8022#8.0»,
  «US:9006#0.0»,
  «US:9037#0.0»,
  «US:9041#1.0»,
  «US:9501#25.0»,
  «US:9503#60.0»,
  «US:9503#61.0»,
  «US:9503#62.0»,
  «US:9509#31.0»,
  «US:9701#25.0»,
  «US:9704#18.0»,
  «US:9706#30.0»,
  «US:9711#21.0»,
  «US:9721#0.0»,
  «US:9812#21.0»,
  «US:9812#22.0»,
  «US:9812#23.0»,
  «US:9812#24.0»,
  «US:9812#25.0»]

private def group14 : List Site := [
  «US:9812#26.0»,
  «US:9812#27.0»,
  «US:9812#28.0»,
  «US:9812#29.0»,
  «US:9816#19.0»,
  «US:9816#20.0»,
  «US:9816#21.0»,
  «US:9816#22.0»,
  «US:9816#23.0»,
  «US:9816#24.0»,
  «US:9816#153.0»,
  «US:9817#10.0»,
  «US:9820#17.0»,
  «US:9825#3.0»,
  «US:9826#18.0»,
  «US:9826#19.0»,
  «US:9826#20.0»,
  «US:9826#21.0»,
  «US:9826#29.0»,
  «US:9826#35.0»,
  «US:9826#36.0»,
  «US:9826#37.0»,
  «US:9826#95.0»,
  «US:9826#98.0»]

def sites : List Site := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14].flatten

end TaxLaw.ReviewCatalogue
