import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureDelinquentParcelBiddingLaw
open Lean

inductive Code where
  | ca3692
  | ca3692x1
  | ca3692x2
  | ca3692x3
  | ca3693v20224515
  | ca3693v20224516
  | ca3698
  | ca3698x5
  | ca3793x1
  | ca3698x7
  | ca3706
  | ca3706x1
  | ca3707
  | ca3695
  | ca3695x4
  | ca3695x5
  | ca3791x4
  | ca3795x5
  | ca3794x3
  | ca3791x5
  | ca3793
  | ca3797
  | ca3804
  | ca3712
  | ca3710
  | ca3716
  | ca3718
  | ca3720
  | ca3724
  | ca3805
  | ca3811
  | ca3725
  | ca3809
  | ca3728
  | ca3729
  | ca3728x1
  | ca3731
  | ca3731x1
  | ca4505
  | ca4511
  | ca4523
  | ca4528
  | ca4524
  | ca4531
  | ca4527
  | ca4651
  | ca4653x7
  | ca4656x4
  | ca4672x1
  | ca4672
  | ca4672x3
  | ca4673x1
  | ca4675x1
  | ca4675
  | ca4676
  | ca4701
  | ca4702
  | ca4702x5
  | ca4703
  | ca4703x2
  | ca4705
  | ca4709
  | ca4708
  | ca4710
  | ca4711
  | ca4717
  | ca4804
  | ca4806
  | ca4808
  | ca4831
  | ca4836
  | ca4836x5
  | ca4838
  | ca4840
  | ca4842
  | ca4833x1
  | ca4985x3
  | ca4985x5
  | ca4837x5
  | ca4911
  | ca4911x1
  | ca4913
  | ca4920
  | ca4922
  | ca4947
  | ca4948
  | ca4985x05
  | ca4985x1
  | ca4985
  | ca4985x2
  | ca4986
  | ca4986x8
  | ca5011
  | ca4986x5
  | ca4986x6
  | ca4991
  | ca4992
  | ca5029
  | ca5061
  | ca5062
  | ca5063
  | ca5081
  | ca5082x1
  | ca5082
  | ca5084
  | ca5086
  | ca5086x2
  | ca5090
  | ca5091
  | ca5096x7
  | ca5096x1
  | ca5096
  | ca5097x02
  | ca5097x2
  | ca5097
  | ca5104
  | ca5105
  | ca5109
  | ca5096x8
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca3692 => "3692"
  | .ca3692x1 => "3692.1"
  | .ca3692x2 => "3692.2"
  | .ca3692x3 => "3692.3"
  | .ca3693v20224515 => "CA:3693@RTC3693.20224515"
  | .ca3693v20224516 => "CA:3693@RTC3693.20224516"
  | .ca3698 => "3698"
  | .ca3698x5 => "3698.5"
  | .ca3793x1 => "3793.1"
  | .ca3698x7 => "3698.7"
  | .ca3706 => "3706"
  | .ca3706x1 => "3706.1"
  | .ca3707 => "3707"
  | .ca3695 => "3695"
  | .ca3695x4 => "3695.4"
  | .ca3695x5 => "3695.5"
  | .ca3791x4 => "3791.4"
  | .ca3795x5 => "3795.5"
  | .ca3794x3 => "3794.3"
  | .ca3791x5 => "3791.5"
  | .ca3793 => "3793"
  | .ca3797 => "3797"
  | .ca3804 => "3804"
  | .ca3712 => "3712"
  | .ca3710 => "3710"
  | .ca3716 => "3716"
  | .ca3718 => "3718"
  | .ca3720 => "3720"
  | .ca3724 => "3724"
  | .ca3805 => "3805"
  | .ca3811 => "3811"
  | .ca3725 => "3725"
  | .ca3809 => "3809"
  | .ca3728 => "3728"
  | .ca3729 => "3729"
  | .ca3728x1 => "3728.1"
  | .ca3731 => "3731"
  | .ca3731x1 => "3731.1"
  | .ca4505 => "4505"
  | .ca4511 => "4511"
  | .ca4523 => "4523"
  | .ca4528 => "4528"
  | .ca4524 => "4524"
  | .ca4531 => "4531"
  | .ca4527 => "4527"
  | .ca4651 => "4651"
  | .ca4653x7 => "4653.7"
  | .ca4656x4 => "4656.4"
  | .ca4672x1 => "4672.1"
  | .ca4672 => "4672"
  | .ca4672x3 => "4672.3"
  | .ca4673x1 => "4673.1"
  | .ca4675x1 => "4675.1"
  | .ca4675 => "4675"
  | .ca4676 => "4676"
  | .ca4701 => "4701"
  | .ca4702 => "4702"
  | .ca4702x5 => "4702.5"
  | .ca4703 => "4703"
  | .ca4703x2 => "4703.2"
  | .ca4705 => "4705"
  | .ca4709 => "4709"
  | .ca4708 => "4708"
  | .ca4710 => "4710"
  | .ca4711 => "4711"
  | .ca4717 => "4717"
  | .ca4804 => "4804"
  | .ca4806 => "4806"
  | .ca4808 => "4808"
  | .ca4831 => "4831"
  | .ca4836 => "4836"
  | .ca4836x5 => "4836.5"
  | .ca4838 => "4838"
  | .ca4840 => "4840"
  | .ca4842 => "4842"
  | .ca4833x1 => "4833.1"
  | .ca4985x3 => "4985.3"
  | .ca4985x5 => "4985.5"
  | .ca4837x5 => "4837.5"
  | .ca4911 => "4911"
  | .ca4911x1 => "4911.1"
  | .ca4913 => "4913"
  | .ca4920 => "4920"
  | .ca4922 => "4922"
  | .ca4947 => "4947"
  | .ca4948 => "4948"
  | .ca4985x05 => "4985.05"
  | .ca4985x1 => "4985.1"
  | .ca4985 => "4985"
  | .ca4985x2 => "4985.2"
  | .ca4986 => "4986"
  | .ca4986x8 => "4986.8"
  | .ca5011 => "5011"
  | .ca4986x5 => "4986.5"
  | .ca4986x6 => "4986.6"
  | .ca4991 => "4991"
  | .ca4992 => "4992"
  | .ca5029 => "5029"
  | .ca5061 => "5061"
  | .ca5062 => "5062"
  | .ca5063 => "5063"
  | .ca5081 => "5081"
  | .ca5082x1 => "5082.1"
  | .ca5082 => "5082"
  | .ca5084 => "5084"
  | .ca5086 => "5086"
  | .ca5086x2 => "5086.2"
  | .ca5090 => "5090"
  | .ca5091 => "5091"
  | .ca5096x7 => "5096.7"
  | .ca5096x1 => "5096.1"
  | .ca5096 => "5096"
  | .ca5097x02 => "5097.02"
  | .ca5097x2 => "5097.2"
  | .ca5097 => "5097"
  | .ca5104 => "5104"
  | .ca5105 => "5105"
  | .ca5109 => "5109"
  | .ca5096x8 => "5096.8"

def Code.words : Code → List String
  -- CA:3692@RTC3692.20224514
  | .ca3692 =>
    ["(a) The tax collector shall attempt to sell tax-defaulted property, as provided in this chapter, within four years of the time that the property becomes subject to sale for nonpayment of taxes unless, by other provisions of law, the property is not subject to sale. If there are no acceptable bids at the attempted sale, the tax collector shall attempt to sell the property at intervals of no more than six years until the property is sold.",
    "(b) When oil, gas, or mineral rights are subject to sale for nonpayment of taxes, the tax collector may offer the interest at minimum bid to the holders of outstanding interests where the interest subject to sale is a partial interest or, where the interest subject to sale is a complete and undivided interest, to the owner or owners of the property to which the oil, gas, or mineral rights are appurtenant.",
    "(c) When parcels that are rendered unusable by their size, location, or other conditions are subject to sale for nonpayment of taxes, the tax collector may offer the parcel, at a minimum bid, to owners of contiguous parcels or to a holder of record of either a predominant easement or a right-of-way easement. If the parcel is sold to a contiguous property owner, the tax collector shall require that the successful bidder request the assessor and the planning director to combine the unusable parcel with the bidder’s own parcel as a condition of sale.",
    "(d) Sealed bid sale procedures shall be used when offers are made pursuant to subdivision (b) or subdivision (c), and the property shall be sold to the highest eligible bidder. The offers shall remain in effect for 30 days or until notice is given pursuant to Section 3702, whichever is later. If the highest bidder does not consummate the sale within the time period determined by the tax collector, the tax collector may offer the property to the next highest bidder at their bid price.",
    "(e) The Notice to the Board of Supervisors and Notice of Intended Sale of Tax-Defaulted Property shall indicate that any parcel remaining unsold may be reoffered within a 90-day period and any new parties of interest shall be notified in accordance with Section 3701. This subdivision does not apply to properties sold pursuant to Chapter 8 (commencing with Section 3771)."]
  -- CA:3692.1@RTC3692.1.200419413
  | .ca3692x1 =>
    ["Notwithstanding any other provision of law, for purposes of this chapter, all of the following apply:",
    "(a) “Close of auction” means the date and time for which the tax collector, or his or her designee, provides public notice of both of the following:",
    "(1) That no additional property will be offered for sale for that public auction.",
    "(2) That bidding for that public auction will end.",
    "(b) “Date of the sale” means the date upon which a public auction begins.",
    "(c) “Public auction” means any venue or medium to sell property under this chapter that provides reasonable access to the public to bid on and purchase this property."]
  -- CA:3692.2@RTC3692.2.200419414
  | .ca3692x2 =>
    ["A public auction conducted by electronic media, including the Internet, to sell property under this chapter shall have at least the following operational components:",
    "(a) A component that allows bids to be submitted by computer.",
    "(b) A component that authorizes the tax collector to accept bids for as long as he or she deems necessary."]
  -- CA:3692.3@RTC3692.3.200419415
  | .ca3692x3 =>
    ["(a) All property sold under this chapter is offered and sold as is.",
    "(b) The state, the county, and an employee of these entities acting in the employee’s official capacity in preparing, conducting, and executing a sale of property under this chapter, are not liable for any of the following:",
    "(1) Known or unknown conditions of this property, including, but not limited to, errors in the assessor’s records pertaining to improvement of the property.",
    "(2) The failure of a device that is not owned, operated, and managed by the state or county, that prevents a person from participating in any sale under this chapter. For purposes of this paragraph, “device” includes, but is not limited to, computer hardware, a computer network, a computer software application, and a computer Web site."]
  -- CA:3693@RTC3693.20224515
  | .ca3693v20224515 =>
    ["(a) With the exception of the sealed bid sale procedures authorized under Section 3692 and of the procedures authorized in subdivisions (b) and (c), all sales pursuant to this chapter shall be at public auction to the highest bidder. The amount of the high bid shall be paid by any method of payment authorized by Section 2502, 2503.2, or 2504, which method is at the discretion of the tax collector. Unless otherwise specified by the tax collector, payment is due on or before the close of auction.",
    "(b) For nonresidential commercial property, if the highest bidder does not consummate the sale within the time period determined by the tax collector, the tax collector may offer the property to the next highest bidder at their bid price.",
    "(c) If a sale occurs at a public auction for a parcel of property subject to this chapter and the sale is unconsummated, if the next public auction for that parcel of property occurs more than one year after the date of that first auction and the highest bidder does not consummate that subsequent sale within the time period determined by the tax collector, the tax collector may offer that property, regardless of type, for sale to the next highest bidder at their price.",
    "(d) The tax collector may require a person to submit a deposit, by any method of payment authorized by Section 2502, 2503.2, or 2504, for the purposes specified in this subdivision. A tax collector requiring a deposit pursuant to Section 3693.1 may determine, and shall provide public notice before the date of the sale upon determining, all of the following:",
    "(1) The method of payment of this deposit.",
    "(2) The amount of this deposit.",
    "(3) The due date of this deposit.",
    "(4) Whether the deposit will be applied for one or more of the following purposes:",
    "(A) As a condition to submitting a bid on property that is being sold under this chapter.",
    "(B) As a payment toward specified property that is being sold under this chapter. If a deposit is applied for this purpose, the deposit may be applied as payment toward more than one specified property based upon the amount of the minimum bid for each property.",
    "(e) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:3693@RTC3693.20224516
  | .ca3693v20224516 =>
    ["(a) With the exception of the sealed bid sale procedures authorized under Section 3692, all sales pursuant to this chapter shall be at public auction to the highest bidder. The amount of the high bid shall be paid by any method of payment authorized by Section 2502, 2503.2, or 2504, which method is at the discretion of the tax collector. Unless otherwise specified by the tax collector, payment is due on or before the close of auction.",
    "(b) The tax collector may require a person to submit a deposit, by any method of payment authorized by Section 2502, 2503.2, or 2504, for the purposes specified in this subdivision. A tax collector requiring a deposit pursuant to Section 3693.1 may determine, and shall provide public notice before the date of the sale upon determining, all of the following:",
    "(1) The method of payment of this deposit.",
    "(2) The amount of this deposit.",
    "(3) The due date of this deposit.",
    "(4) Whether the deposit will be applied for one or more of the following purposes:",
    "(A) As a condition to submitting a bid on property that is being sold under this chapter.",
    "(B) As a payment toward specified property that is being sold under this chapter. If a deposit is applied for this purpose, the deposit may be applied as payment toward more than one specified property based upon the amount of the minimum bid for each property.",
    "(c) This section shall become operative on January 1, 2029."]
  -- CA:3698@RTC3698.1939529
  | .ca3698 =>
    ["To make any sale under this chapter, the tax collector shall transmit a notice to the board of supervisors, stating:",
    "(a) His intention to make a sale under this chapter, and the type of sale;",
    "(b) A description of the property to be sold;",
    "(c) The minimum price at which it is proposed to sell the property."]
  -- CA:3698.5@RTC3698.5.20176011
  | .ca3698x5 =>
    ["(a) Except as provided in Section 3698.7, the minimum price at which property may be offered for sale pursuant to this chapter shall be an amount not less than the total amount necessary to redeem, plus costs and the outstanding balance of any property tax postponement loan. For purposes of this subdivision:",
    "(1) The “total amount necessary to redeem” is the sum of the following:",
    "(A) The amount of defaulted taxes.",
    "(B) Delinquent penalties and costs.",
    "(C) Redemption penalties.",
    "(D) A redemption fee.",
    "(2) “Costs” are those amounts described in subdivision (c) of Section 3704.7, subdivisions (a) and (b) of Section 4112, Sections 4672, 4672.1, 4672.2, 4673, and subdivision (b) of Section 4673.1.",
    "(3) The “outstanding balance of any property tax postponement loan” is the sum of the following:",
    "(A) The tax payments made by the Controller’s office on behalf of the claimant in the Property Tax Postponement Program.",
    "(B) Accrued interest pursuant to Section 16183 of the Government Code, subject to Sections 20644 and 20644.5.",
    "(C) Other associated fees and penalties as deemed appropriate by law.",
    "(D) Less any payments already made on the property tax postponement loan.",
    "(b) This section shall not apply to property or interests that qualify for sale in accordance with the provisions of subdivisions (b) and (c) of Section 3692.",
    "(c) If property or property interests have been offered for sale at least once and the tax collector has received no acceptable bids for that property or those interests at the minimum price determined pursuant to subdivision (a), the tax collector may, in his or her discretion and with the approval of the board of supervisors, offer that same property or those interests at the same or next scheduled sale at a minimum price that the tax collector deems appropriate in light of the most current assessed valuation of that property or those interests, or any unique circumstance with respect to that property or those interests.",
    "(d) The current owner of tax-defaulted property subject to sale under this chapter shall not purchase that property, directly or indirectly, at a price below the minimum price determined pursuant to subdivision (a). No deed shall be transferred to the purchaser if the property is purchased, directly or indirectly, by the current owner for lower than the minimum price determined pursuant to subdivision (a)."]
  -- CA:3793.1@RTC3793.1.201470324
  | .ca3793x1 =>
    ["(a) The sales price of any property sold under this article shall include, at a minimum, the amounts of all of the following:",
    "(1) All defaulted taxes and assessments, and all associated penalties and costs.",
    "(2) Redemption penalties and fees incurred through the month of the sale.",
    "(3) All costs of the sale.",
    "(4) The outstanding balance of any property tax postponement loan.",
    "(b) If the property or property interests have been offered for sale under the provisions of Chapter 7 (commencing with Section 3691) at least once and no acceptable bids therefor have been received, the tax collector may, in his or her discretion and with the approval of the board of supervisors, offer that property or those interests at a minimum price that the tax collector deems appropriate.",
    "(c) The board of supervisors may permit a nonprofit organization to purchase property or property interests by way of installment payments.",
    "(d) For purposes of this section, the “outstanding balance of any property tax postponement loan” is the sum of the following:",
    "(1) The tax payments made by the State Controller’s office on behalf of the claimant in the Property Tax Postponement Program.",
    "(2) Accrued interest pursuant to Section 16183 of the Government Code, subject to Sections 20644 and 20644.5.",
    "(3) Other associated fees and penalties as deemed appropriate by law.",
    "(4) Less any payments already made on the property tax postponement loan."]
  -- CA:3698.7@RTC3698.7.201470323
  | .ca3698x7 =>
    ["(a) With respect to property for which a property tax welfare exemption has been granted and that has become tax defaulted, the minimum price at which the property may be offered for sale pursuant to this chapter shall be the higher of the following:",
    "(1) Fifty percent of the fair market value of the property. For the purposes of this paragraph, “fair market value” means the amount as defined in Section 110 as determined pursuant to an appraisal of the property by the county assessor within one year immediately preceding the date of the public auction. From the proceeds of the sale, there shall be distributed to the county general fund an amount to reimburse the county for the cost of appraising the property. The value of the property as determined by the assessor pursuant to an appraisal shall be conclusively presumed to be the fair market value of the property for the purpose of determining the minimum price at which the property may be offered for sale.",
    "(2) The total amount necessary to redeem, plus costs and the outstanding balance of any property tax postponement loan. For purposes of this paragraph:",
    "(A) The “total amount necessary to redeem” is the sum of the following:",
    "(i) The amount of defaulted taxes.",
    "(ii) Delinquent penalties and costs.",
    "(iii) Redemption penalties.",
    "(iv) A redemption fee.",
    "(B) “Costs” are those amounts described in subdivision (c) of Section 3704.7, subdivisions (a) and (b) of Section 4112, Sections 4672, 4672.1, 4672.2, and 4673, and subdivision (b) of Section 4673.1.",
    "(3) The “outstanding balance of any property tax postponement loan” is the sum of the following:",
    "(A) The tax payments made by the State Controller’s office on behalf of the claimant in the Property Tax Postponement Program.",
    "(B) Accrued interest pursuant to Section 16183 of the Government Code, subject to Sections 20644 and 20644.5.",
    "(C) Other associated fees and penalties as deemed appropriate by law.",
    "(D) Less any payments already made on the property tax postponement loan.",
    "(b) This section shall not apply to property or interests that qualify for sale in accordance with the provisions of subdivisions (b) and (c) of Section 3692.",
    "(c) Where property or property interests have been offered for sale at least once and no acceptable bids therefor have been received, at the minimum price determined pursuant to subdivision (a), the tax collector may, in his or her discretion and with the approval of the board of supervisors, offer that same property or those interests at the same or next scheduled sale at a minimum price that the tax collector deems appropriate in light of the most current assessed valuation of that property or those interests, or any unique circumstance with respect to that property or those interests."]
  -- CA:3706@RTC3706.20254622
  | .ca3706 =>
    ["If the property is not redeemed before the close of business on the last business day prior to the date of the sale of the property, the tax collector shall sell the property at public auction to the highest bidder at the time and place fixed.",
    "In the case of a sale at public auction, no bid shall be accepted for a sum less than the minimum price approved in the resolution of the board of supervisors; provided, however, the tax collector may reduce the minimum price under any of the following circumstances:",
    "(a) If a partial redemption has been made under Chapter 2 (commencing with Section 4131) of Part 7 of Division 1.",
    "(b) If a partial cancellation has been made under Chapter 4 (commencing with Section 4985) of Part 9 of Division 1 after that price was fixed, by not more than the ratio that the delinquency on the portion so redeemed or canceled bears to the delinquency upon the whole.",
    "(c) If the total amount necessary to redeem is decreased due to the removal or reduction of default taxes resulting from the removal or reduction of a special assessment or a direct charge against the property."]
  -- CA:3706.1@RTC3706.1.200526412
  | .ca3706x1 =>
    ["The tax collector may postpone the tax sale or any portion thereof under the following conditions:",
    "(a) Notice of any postponement of a public auction tax sale shall be made by the tax collector who, by public declaration at the time and place originally fixed for the public auction, may postpone the sale to a new time, date, and place. No other notice of the postponed public auction need be given if the date for the new time, date, and place is within seven days of the time originally fixed for the sale.",
    "(b) Notice of any postponed sealed-bid sale or postponed public auction sale that is scheduled to be held not less than eight days nor more than 90 days from the time originally fixed for the sale shall be made pursuant to the same provisions followed in providing notice of the original sale to parties of interest, as defined in Section 4675."]
  -- CA:3707@RTC3707.20182841
  | .ca3707 =>
    ["(a) (1) The right of redemption terminates at the close of business on the last business day prior to the commencement date of the tax sale.",
    "(2) The commencement of the tax sale constitutes the actual sale date regardless of auction conclusion.",
    "(3) The taxpayer loses all rights during the auction period for failure to redeem the property by the final redemption date.",
    "(4) If the tax collector approves a sale as a credit transaction and does not receive full payment on or before the date upon which the tax collector requires pursuant to Section 3693.1, the right of redemption is revived on the next business day following that date.",
    "(b) Notwithstanding any other provision of law, any remittance sent by mail for redemption of tax-defaulted property must be received in the tax collector’s office prior to the time established in paragraph (1) of subdivision (a).",
    "(c) The sale shall be deemed complete when full payment has been received by the tax collector.",
    "(d) The right of redemption revives if the property is not sold.",
    "(e) If the tax-defaulted property is not redeemed prior to the redemption termination deadline specified in paragraph (1) of subdivision (a), any person or entity with title of record to the property shall lose all rights in the property, including all legal and equitable interest therein. If the right of redemption is revived pursuant to paragraph (4) of subdivision (a) or pursuant to subdivision (d), any person or entity with title of record to the property shall regain all rights in the property, including all legal and equitable interest therein.",
    "(f) Nothing in this section affects the distribution of proceeds pursuant to Chapter 1.3 (commencing with Section 4671) of Part 8.",
    "(g) This section shall apply regardless of whether the tax collector or his or her designee conducts the tax sale in person."]
  -- CA:3695@RTC3695.20241231
  | .ca3695 =>
    ["(a) If the governing body of any taxing agency does not, before the date of the first publication of notice of intended sale pursuant to Sections 3702 and 3703, file with the tax collector and the board of supervisors certified copies of a resolution adopted by the governing body objecting to the sale, the taxing agency has consented to the sale. If the taxing agency consents to the sale the lien of its taxes or assessments and any rights which it may have to the property as a result of these taxes or assessments are canceled by a sale under this chapter and it is entitled to its proper share of the proceeds deposited in the delinquent tax sale trust fund. If the taxing agency does object to the sale, the lien of its taxes or assessments or any rights which the taxing agency may have to the property are not affected by a sale under this chapter. Provided, however, that any taxing agency that is also a revenue district may not object to a sale unless it files with this objection an executed proposed agreement under Chapter 8 of this part to purchase the property, but not including an option to purchase, at a price not less than the minimum bid.",
    "(b) If a taxing agency that is not also a revenue district objects to the sale and, before the date of the first publication of notice of intended sale pursuant to Sections 3702 and 3703, applies in writing to the board of supervisors to purchase the property under Chapter 8 of this part at a price equal to that approved by the board of supervisors, or upon a pro rata division of the proceeds of a sale as may be provided under Chapter 8, the tax collector shall not proceed with the sale."]
  -- CA:3695.4@RTC3695.4.20006061
  | .ca3695x4 =>
    ["In addition to the provisions in Section 3695 relative to objections to sales, the state or city or any taxing agency or revenue district may file with the county tax collector written objection to the sale of, along with an application to purchase in accordance with Chapter 8 (commencing with Section 3771), any property that is or may be needed for public use. The written objection shall specify the description of the property needed, whether the fee or an easement is required, and the public purpose to which the property is intended to be devoted.",
    "The objection and application shall be filed with the tax collector before the date of the first publication of the notice of intended sale pursuant to Sections 3702 and 3703. If the state, a city, taxing agency, or revenue district files an objection and application in compliance with this section, the tax collector may not proceed with the sale of the subject property."]
  -- CA:3695.5@RTC3695.5.20006062
  | .ca3695x5 =>
    ["In addition to the provisions of Sections 3695 and 3695.4 relative to objections to sales, any nonprofit organization may file with the county tax collector written objection to the sale for taxes of, and a written application to purchase in accordance with Chapter 8 (commencing with Section 3771), any residential or vacant real property that the nonprofit organization states in writing that it will:",
    "(a) In the case of residential real property, rehabilitate and sell or rent to, or otherwise use the property to serve, low-income persons.",
    "(b) In the case of vacant real property, construct residential dwellings on the property and sell or rent the property to low-income persons, otherwise use the property to serve low-income persons, or dedicate the vacant property to public use, including those uses referred to in subdivision (a).",
    "The objection and application shall be filed with the tax collector before the date of the first publication or posting of the notice of intended sale pursuant to Sections 3702 and 3703. If the nonprofit organization files an objection and application in compliance with this section and with any conditions of sale established pursuant to Section 3795.5, the tax collector may not proceed with the sale of the property.",
    "The terms “nonprofit organization,” “low-income persons” and “rehabilitation” shall have the same meaning in this section as in Chapter 8 (commencing with Section 3771)."]
  -- CA:3791.4@RTC3791.4.2009175
  | .ca3791x4 =>
    ["(a) When residential or vacant property has been tax defaulted for five years or more, or three years or more after the property has become tax defaulted and is subject to a nuisance abatement lien, that property may, with the approval of the board of supervisors of the county in which it is located, be purchased pursuant to this chapter by a nonprofit organization, provided that:",
    "(1) In the case of residential property, the nonprofit organization shall rehabilitate and sell or rent to, or otherwise use the property to serve, low-income persons.",
    "(2) In the case of vacant property, the nonprofit organization shall construct residential dwellings on the property and sell or rent the property to low-income persons, otherwise use the property to serve low-income persons, or dedicate the vacant property to public use.",
    "(b) The terms and conditions of any conveyance to a nonprofit corporation pursuant to this section shall be specified in the deed or other instrument of conveyance."]
  -- CA:3795.5@RTC3795.5.20022692
  | .ca3795x5 =>
    ["In the case of an agreement involving a nonprofit organization, the board of supervisors may establish conditions of sale, including reporting, to assure the completion of rehabilitation within a reasonable time and maximum benefit to low-income persons. These conditions shall include, but are not limited to, the following:",
    "(a) Requiring compliance with a jurisdiction’s consolidated plan or a community development plan.",
    "(b) Articles of incorporation filed with the Secretary of State, stating that the organization is incorporated for the purposes specified in subdivision (b) of Section 3772.5."]
  -- CA:3794.3@RTC3794.3.20251491
  | .ca3794x3 =>
    ["(a) A sale under this chapter shall take place only if approved by the board of supervisors.",
    "(b) The board of supervisors shall not approve a sale under this chapter unless it conducts a hearing, with notice, and based upon substantial evidence in light of the whole record, makes either of the following findings:",
    "(1) The sale price is greater than or equal to the tax sale value of the property.",
    "(2) The tax sale value of the property is less than the amount necessary to redeem the property in accordance with Section 4102, such that there would be no excess proceeds from a sale under the provisions of Chapter 7 (commencing with Section 3691).",
    "(c) Notice of the hearing required in subdivision (b) shall meet the following requirements:",
    "(1) (A) The tax collector shall mail a copy of the notice at least 45 days prior to the hearing, by registered mail, to the last assessee of each portion of the property and to parties of interest, as defined in Section 4675, at their last known address.",
    "(B) To ascertain the address of the last assessee of the property, an examination shall be made of the assessment of this property on the rolls beginning with the year of delinquency to, and including that of, the last equalized roll. The tax collector shall make reasonable efforts to ascertain the identity and address of parties of interest.",
    "(C) It is not necessary to mail a copy of the notice to any party who files with the tax collector a written acknowledgment of receipt of a copy of the notice or a waiver of the notice. The validity of any sale under this chapter shall not be affected if the tax collector’s reasonable effort fails to disclose the name and last known mailing address of parties of interest or if a party of interest does not receive mailed notice.",
    "(2) The notice shall include all of the following:",
    "(A) A description of the property substantially as described in the agreement.",
    "(B) The name of the last assessee of the property. To ascertain the name of the last assessee of the tax-defaulted property an examination shall be made of the assessment of this property on the last equalized roll, or if this property does not appear thereon, the last previous roll on which it was assessed.",
    "(C) A statement that an agreement for the sale of the property or for an option to purchase it, or both, as applicable, has been proposed with the taxing agency or nonprofit organization named in the agreement.",
    "(D) The proposed sale price of the property.",
    "(E) The date, time, and location of the hearing set forth in subdivision (b).",
    "(F) A statement informing the parties of their rights to appear and present evidence under subdivision (d), and that the sale will not take place unless the board of supervisors makes one of the findings set forth in subdivision (b).",
    "(G) A statement in substantially the following form:",
    "“If you challenge the proposed sale in court, you may be limited to raising only those issues you or someone else raised at the hearing described in this notice, or in written correspondence delivered to the county at, or prior to, the hearing.”",
    "(d) The assessee and all parties of interest shall each have the right to appear at the hearing and to present any relevant evidence regarding the value of the property or the existence or amount of excess proceeds to which they may be entitled under Section 3797. That evidence may be presented to the board of supervisors at the hearing or in writing any time prior to the hearing. Any evidence presented will become part of the record considered by the board of supervisors under subdivision (b).",
    "(e) Any costs incurred in conducting the hearing and making the findings set forth in this section shall be paid by the taxing agency or nonprofit organization by which the property is to be or may be purchased.",
    "(f) Any determination made by the board of supervisors under subdivision (b) may be challenged by filing a petition for judicial review in the superior court of the county within 45 days following the issuance of the decision by the board. The petition shall name the county as a respondent and shall clearly state the grounds upon which the petitioner alleges the determination is unlawful or unsupported by substantial evidence.",
    "(g) Judicial review under subdivision (f) shall be conducted pursuant to Section 1094.5 of the Code of Civil Procedure. The court shall review the administrative record of the hearing before the board of supervisors to determine whether the board’s decision is supported by substantial evidence in the administrative record. No new evidence shall be introduced in the judicial review proceeding, except as provided in subdivision (e) of Section 1094.5 of the Code of Civil Procedure.",
    "(h) Notice of the right to judicial review and the applicable deadlines shall be included in the written notice of the board’s determination provided to all parties who appeared at the hearing or submitted written evidence.",
    "(i) If the superior court determines that the decision of the board of supervisors was not supported by substantial evidence or that the board otherwise failed to follow the requirements of this chapter, the court may vacate the decision and remand the matter to the board of supervisors for further proceedings consistent with the court’s determination.",
    "(j) For purposes of this section, “tax sale value” means the amount that typically could be realized from the sale of the property at a properly advertised and conducted public auction under the provisions of Chapter 7 (commencing with Section 3691)."]
  -- CA:3791.5@RTC3791.5.1978430
  | .ca3791x5 =>
    ["Any agreement under this chapter may include a provision for payment to the county treasurer while the property is in public ownership and rented, leased, or sold on contract by the taxing agency of an amount agreed upon by the board of supervisors and the taxing agency in lieu of taxes on such property.",
    "Any payment in lieu of taxes, required by an agreement under this chapter, shall be received by the county tax collector and shall be distributed among the county and revenue districts of the county in the same manner as provided for the distribution of taxes in Section 4656.2."]
  -- CA:3793@RTC3793.199470535
  | .ca3793 =>
    ["Any agreement under this article may:",
    "(a) Cover any tax-defaulted property without regard to the boundaries of the parcels which were assessed.",
    "(b) Provide for sale of various portions of the property at various prices and on various terms and for an option to purchase any remaining portion."]
  -- CA:3797@RTC3797.198498866
  | .ca3797 =>
    ["The notice of agreement shall state:",
    "(a) A description of the property substantially as described in the agreement.",
    "(b) The name of the last assessee of the property. To ascertain the name of the last assessee of the tax-defaulted property an examination shall be made of the assessment of this property on the last equalized roll, or if this property does not appear thereon, the last previous roll on which it was assessed.",
    "(c) That an agreement for the sale of the property or for an option to purchase it, or both, as the case may be, has been made by the board of supervisors of the county with the taxing agency or nonprofit organization named in the agreement and has been approved by the Controller.",
    "(d) That a copy of the agreement is on file in the office of the board of supervisors.",
    "(e) If the right to redeem the property has not already been terminated, there shall also be a statement that unless the property is redeemed before the agreement becomes effective, the right of redemption will cease.",
    "(f) The date and time that the agreement will become effective.",
    "(g) That parties of interest, as defined in Section 4675, have the right to file a claim with the county for any proceeds received by the tax collector under the agreement which are in excess of the liens and costs required to be paid from the proceeds.",
    "(h) If excess proceeds result from the agreement, notice will be given to parties of interest pursuant to law."]
  -- CA:3804@RTC3804.199252328
  | .ca3804 =>
    ["(a) If any portion of the property is not so redeemed, the tax collector shall, without charge, execute to the purchaser a deed of the property as to which either:",
    "(1) The agreement provides that no payment is to be made by the purchaser, or",
    "(2) There has been paid the purchase price in compliance with the terms of the agreement.",
    "(b) The tax collector shall promptly deliver the deed described in subdivision (a) to the county recorder for recordation and shall send a conformed copy of that deed to the Controller. The recorder shall record the deed and prepare necessary conformed copies without charge."]
  -- CA:3712@RTC3712.20112881
  | .ca3712 =>
    ["The deed conveys title to the purchaser free of all encumbrances of any kind existing before the sale, except:",
    "(a) Any lien for installments of taxes and special assessments, that installments will become payable upon the secured roll after the time of the sale.",
    "(b) The lien for taxes or assessments or other rights of any taxing agency that does not consent to the sale under this chapter.",
    "(c) Liens for special assessments levied upon the property conveyed that were, at the time of the sale under this chapter, not included in the amount necessary to redeem the tax-defaulted property, and, where a taxing agency that collects its own taxes has consented to the sale under this chapter, not included in the amount required to redeem from sale to the taxing agency.",
    "(d) Easements of any kind, including prescriptive, constituting servitudes upon or burdens to the property; water rights, the record title to which is held separately from the title to the property; and restrictions of record.",
    "(e) Unaccepted, recorded, irrevocable offers of dedication of the property to the public or a public entity for a public purpose, and recorded options of any taxing agency to purchase the property or any interest therein for a public purpose.",
    "(f) Unpaid assessments under the Improvement Bond Act of 1915 (Division 10 (commencing with Section 8500) of the Streets and Highways Code) that are not satisfied as a result of the sale proceeds being applied pursuant to Chapter 1.3 (commencing with Section 4671) of Part 8, or that are being collected through a foreclosure action pursuant to Part 14 (commencing with Section 8830) of Division 10 of the Streets and Highways Code. A sale pursuant to this chapter shall not nullify, eliminate, or reduce the amount of a foreclosure judgment pursuant to Part 14 (commencing with Section 8830) of Division 10 of the Streets and Highways Code.",
    "(g) Any federal Internal Revenue Service liens that, pursuant to provisions of federal law, are not discharged by the sale, even though the tax collector has provided proper notice to the Internal Revenue Service before that date.",
    "(h) Unpaid special taxes under the Mello-Roos Community Facilities Act of 1982 (Chapter 2.5 (commencing with Section 53311) of Part 1 of Division 2 of Title 5 of the Government Code) that are not satisfied as a result of the sale proceeds being applied pursuant to Chapter 1.3 (commencing with Section 4671) of Part 8, or that are being collected through a foreclosure action pursuant to Section 53356.1 of the Government Code. A sale pursuant to this chapter shall not nullify, eliminate, or reduce the amount of a foreclosure judgment pursuant to Section 53356.1 of the Government Code."]
  -- CA:3710@RTC3710.200419424
  | .ca3710 =>
    ["In addition to the usual provisions of a deed conveying real property, the deed shall specify all of the following:",
    "(a) That the legally levied taxes on the subject property were duly declared to be in default and were a lien on the property.",
    "(b) That the tax collector, pursuant to a statutory power of sale, has sold the property.",
    "(c) If a taxing agency objected to the sale, the fact of the objection and the name of the objecting taxing agency.",
    "(d) The name of the purchaser, the date the property was sold, and the amount for which the property was sold.",
    "(e) That the property is therefore conveyed to the purchaser according to law."]
  -- CA:3716@RTC3716.20136077
  | .ca3716 =>
    ["Within 30 days after the sale, the tax collector shall report to the assessor the following:",
    "(a) The name of the purchaser.",
    "(b) The date the property was sold.",
    "(c) The amount for which the property was sold.",
    "(d) The description of the property conveyed."]
  -- CA:3718@RTC3718.19751053
  | .ca3718 =>
    ["The tax collector shall deposit the money received from the sale like tax collections and shall immediately transmit a report of sale to the county treasurer and a duplicate of the report to the county auditor. The report shall show:",
    "(a) The cost of advertising the sale, including but not limited to the published notice required by Section 3702.",
    "(b) The sums received for individual parcels.",
    "(c) Identification of the parcels by year, page and number of the delinquent and current roll.",
    "(d) The cost of recording the deeds."]
  -- CA:3720@RTC3720.1951484
  | .ca3720 =>
    ["On receipt of the duplicate report of sale, the auditor shall mail a copy of it to the secretary or clerk of the governing board of each taxing agency, not also a revenue district, and other than the State and the county, entitled to levy taxes or assessments on the property sold. He shall also enclose a notice for claims, specifying:",
    "(a) A description of the property.",
    "(b) That claims on the amount received from the sale shall be made within 60 days after the mailing of the notice for claims.",
    "Such duplicate copies of report of sale shall be mailed for only those properties on which the taxing agency has consented to sale and thus is entitled to its proper share of the proceeds deposited in the delinquent tax sale trust fund."]
  -- CA:3724@RTC3724.1951484
  | .ca3724 =>
    ["If the share claims are correct or if settlement is made of all disputed claims relating to any parcel, the board of supervisors shall order the money in the delinquent tax sale trust fund received from the sale of the parcel to be distributed under this division among the taxing agencies having filed share claims. There shall also be distributed to the State of California its share of the money received from the sale of the parcel. The auditor shall draw and mail warrants on the delinquent tax sale trust fund in accordance with the order, and the State’s share shall be included in the next semiannual settlement between the county and the State.",
    "Where the county assesses and collects taxes for a taxing agency which is also a revenue district, such taxing agency shall receive its share of the proceeds from any sale as distributed under Chapter 1.3, Part 8, Division 1, of this code, without the necessity of their receiving a copy of the report of sale or of submitting a share claim."]
  -- CA:3805@RTC3805.198531639
  | .ca3805 =>
    ["In addition to the usual provisions of a deed conveying real property, the deed shall specify:",
    "(a) That the real property was subject to a power of sale pursuant to Section 3691 for nonpayment of taxes which had been legally levied and were a lien on the property.",
    "(b) The name of the purchaser.",
    "(c) Any condition deemed necessary to effect compliance with the agreement, including, but not limited to, a condition that the real property be used by the taxing agency or nonprofit organization for the public use specified in the agreement."]
  -- CA:3811@RTC3811.200522181
  | .ca3811 =>
    ["On execution of the deed to the taxing agency or nonprofit organization, the tax collector shall report the following to the Controller, the assessor, and the auditor:",
    "(a) The name of the purchaser.",
    "(b) The effective date of the sale and the date of the transfer of the deed to the taxing agency or nonprofit organization.",
    "(c) The amount for which the property was sold.",
    "(d) The description of the property conveyed."]
  -- CA:3725@RTC3725.2012162167
  | .ca3725 =>
    ["(a) A proceeding based on alleged invalidity or irregularity of any proceedings instituted under this chapter can only be commenced in a court if both of the following are satisfied:",
    "(1) The person commencing the proceeding has first petitioned the board of supervisors pursuant to Section 3731 within one year of the date of the execution of the tax collector’s deed.",
    "(2) The proceeding is commenced within one year of the date the board of supervisors determines that a tax deed sold under this part should not be rescinded pursuant to Section 3731.",
    "(b) Sections 351 to 358, inclusive, of the Code of Civil Procedure do not apply to the time within which a proceeding may be brought under this section.",
    "(c) The amendments made to this section by Chapter 288 of the Statutes of 2011 shall apply to sales that are completed on or after January 1, 2012."]
  -- CA:3809@RTC3809.198883018
  | .ca3809 =>
    ["A proceeding based on alleged invalidity or irregularity of any agreement or deed executed under this article can only be commenced within one year after the execution of the instrument.",
    "Sections 351 to 358, inclusive, of the Code of Civil Procedure do not apply to the time within which a proceeding may be brought under this section."]
  -- CA:3728@RTC3728.198531633
  | .ca3728 =>
    ["Before holding any tax deed heretofore or hereafter given under this chapter or Chapter 8 (commencing with Section 3771), former Chapter 3 (commencing with Section 3475), former Chapter 4.3 (commencing with Section 3534), or former Sections 3897 and 3897d of the Political Code to be void, the court shall determine the correct amount of taxes, penalties and costs that should be paid upon redemption to discharge the tax and assessment liens of all taxing agencies and revenue districts had the purported tax sale not been held and the court shall order the former owner or other party in interest to pay that amount within six months as follows:",
    "(a) To the purchaser, or his or her grantee or successor in interest, the amount of taxes, penalties and costs expended by him or her as determined by the court in pursuit of title to the property, and when the purchaser at that sale or the grantee in any deed for taxes or his or her grantee or successor in interest is in possession of that property in good faith and claiming the property under a tax deed, which is regular upon its face, and has made permanent improvements thereon, the court shall not make that decree until there has also been repaid to the purchaser or his or her grantee or successor in interest a sum, as determined by the court, equal to the amount by which the value of the property has been enhanced by those permanent improvements; and",
    "(b) To the county tax collector, the balance, if any, of the correct amount as determined by the court that should be paid upon redemption, which shall be distributed by the county to the taxing agencies and revenue districts as redemption money.",
    "If the amounts are not paid in accordance with the order the court shall not hold the tax deed void."]
  -- CA:3729@RTC3729.19951894
  | .ca3729 =>
    ["(a) When a court holds a tax deed given under this chapter or Chapter 8 (commencing with Section 3771), former Chapter 3 (commencing with Section 3475), former Chapter 4.3 (commencing with Section 3534), or former Sections 3897 and 3897d of the Political Code void, the purchaser at tax sale is entitled to a refund from the county of the amount paid as the purchase price in excess of the amount for which he or she has been reimbursed for taxes, penalties, and costs. The refund shall be made in the same manner as a refund of an overpayment of tax, except that the claim shall be presented within one year after the judgment becomes final.",
    "(b) The holder of a tax certificate who received all or any part of the amount paid by the delinquent taxpayer shall not be obligated to make any refund or repayment of any amount to either the purchaser, the county, or any other person. The tax collector may use amounts on deposit in the Tax Certificate Redemption Fund to make the refund, but only to the extent those amounts were paid to the holder of the applicable tax certificate."]
  -- CA:3728.1@RTC3728.1.1945516
  | .ca3728x1 =>
    ["If the amount required to be paid in accordance with Section 3728 of this code is not paid within such six months, the court shall order a new tax deed issued by the county tax collector to the original grantee or his successor in interest as designated in the order. The tax collector shall thereupon execute and deliver a new tax deed which in addition to the usual provisions of a deed conveying real property shall specify:",
    "(a) The oldest year in which a tax lien attached which has not been discharged.",
    "(b) That the court ordered the payment of the correct amount of taxes, penalties and costs, stating the title of the court, the number of the case, the date of the order and the total amount of such taxes, penalties and costs so ordered paid.",
    "(c) That such payment has not been made as ordered by the court.",
    "(d) If the original assessment description was erroneous, the correct description as determined by the court.",
    "Upon proof of the execution and delivery of such tax deed the court shall quiet the title of the grantee and his successors in interest and after such judgment becomes final the tax deed shall be conclusively presumed valid against the claims of any parties to the lawsuit and their successors in interest."]
  -- CA:3731@RTC3731.20112883
  | .ca3731 =>
    ["(a) When a tax deed to a purchaser of property sold by the tax collector pursuant to this part is recorded and it is determined that the property should not have been sold, the sale may be rescinded by the board of supervisors with the written consent of the county legal adviser and the purchaser of the property or a successor in interest in the property, except a bona fide purchaser for value, under any of the following circumstances:",
    "(1) The property has not been transferred or conveyed by the purchaser at the tax sale to a bona fide purchaser for value.",
    "(2) The property has not become subject to a bona fide encumbrance for value subsequent to the recordation of the tax deed.",
    "(b) If the written consent of the purchaser of the property or a successor in interest is not obtained pursuant to subdivision (a), the sale may be rescinded by the board of supervisors pursuant to the circumstances specified in subdivision (a), if both of the following conditions are met:",
    "(1) Notwithstanding Section 3731.1, a hearing is scheduled before the board of supervisors.",
    "(2) (A) A notification is provided to the purchaser of the property or a successor in interest that contains all of the following information:",
    "(i) The date, time, and place of the hearing.",
    "(ii) A description of the property that was sold.",
    "(iii) The reason for rescinding the sale of the property.",
    "(iv) A statement that a refund will be issued to the purchaser of the property or the successor in interest, if applicable, for the purchase amount of the property plus interest at the county pool apportioned rate as specified in Section 5151 from the date of the purchase of the property.",
    "(B) The tax collector shall send the notice, not less than 45 days prior to the date of the hearing, to the purchaser of the property or a successor in interest by certified mail with return receipt requested. The notice shall be sent to the last known mailing address of the purchaser of the property or a successor in interest.",
    "(c) When the sale of tax-defaulted property is rescinded pursuant to this section, the purchaser or a successor in interest is entitled to a refund of the amount paid as the purchase price plus interest at the county pool apportioned rate as specified in Section 5151 from the date of the purchase of the property after rescission of the tax deed is recorded.",
    "(d) The rescission shall be executed by the county tax collector and, if rescinded pursuant to subdivision (a), also by the purchaser or a successor in interest. The signature of both the county tax collector and the purchaser or a successor in interest shall be acknowledged by the county clerk, without charge, and the county tax collector shall then record the rescission with the county recorder, without charge. When the rescission is recorded, the tax deed becomes null and void as though never issued and all provisions of law relating to tax-defaulted property shall apply to the property.",
    "(e) The holder of a tax certificate who received all or any part of the amount paid by the purchaser or a successor in interest shall not be obligated to make any refund or repayment of any amount to the purchaser, the delinquent taxpayer, the county, or any other person. The tax collector may use amounts on deposit in the Tax Certificate Redemption Fund to make the refund, but only to the extent those amounts were paid to the holder of the applicable tax certificate.",
    "(f) Subdivision (b) shall apply to sales that are completed on or after January 1, 2010.",
    "(g) A proceeding may be commenced in a court pursuant to Section 3725 only if the person commencing the proceeding first petitions the board of supervisors to rescind the sale of a tax deed pursuant to this section."]
  -- CA:3731.1@RTC3731.1.198531634.5
  | .ca3731x1 =>
    ["The board of supervisors of any county may, by resolution, authorize any county officer to perform on its behalf any act required or authorized to be performed by the board of supervisors under Section 3731.",
    "The resolution shall enumerate the section, or those portions of the section, to which the authorization is to apply, and shall specify administrative rules and procedures concerning any act performed under the authorization.",
    "The resolution shall require that the county auditor record each act performed under the authorization. The resolution may provide for review by the board of supervisors of any act performed under the authorization, or for periodic reports to the board of supervisors of any or all acts performed under the authorization, or both."]
  -- CA:4505@RTC4505.19966994
  | .ca4505 =>
    ["“Tax certificate” means the intangible property right created upon a sale by the tax collector pursuant to Chapter 3 (commencing with Section 4521) of the right to receive all amounts in respect of a delinquency in connection with secured roll property or property on the supplemental roll.",
    "(a) A tax certificate shall be issued for a separately assessed parcel, or for multiple parcels with separate assessments, that are delinquent or defaulted at the time of the offer of the sale of the tax certificate and not for any subsequent year taxes or assessments. A tax certificate shall identify the parcel or parcels securing the certificate, bear the date of the purchase of the tax certificate, the name of the purchaser (or any successor) of the tax certificate, the total amount due, including taxes and assessments, being assigned to the purchaser of the tax certificate (as they may be reduced pursuant to subdivision (b) of Section 4525), and the purchase price of the tax certificate.",
    "(b) Tax certificates may be in the form of physical certificates or may be in book-entry form, including an electronic medium, in the discretion of the county."]
  -- CA:4511@RTC4511.19959622
  | .ca4511 =>
    ["Any county may, upon the recommendation of the tax collector, and by resolution of the board of supervisors of that county adopted during the fiscal year for which it is to first apply, sell tax certificates. If the board orders the discontinuance of the procedures authorized by this part, all of the following shall occur:",
    "(a) All of the provisions of this part, other than Section 4521, shall remain in full force and effect until all tax certificates have been canceled.",
    "(b) The county shall maintain the Tax Certificate Redemption Fund until all tax certificates have been canceled.",
    "(c) After all tax certificates have been canceled, all funds on deposit in the Tax Certificate Redemption Fund shall be paid to the tax collector to be applied and distributed in the same manner as amounts received from the collection of taxes and assessments and any costs, fees, penalties, or other amounts related thereto."]
  -- CA:4523@RTC4523.19966995
  | .ca4523 =>
    ["The proceeds from the sale of a tax certificate shall be applied as follows:",
    "(a) (1) To the Tax Certificate Redemption Fund, in an amount equal to a minimum of 3 percent of the proceeds from that sale. However, if the amount of the Tax Certificate Redemption Fund is equal to or greater than 3 percent of the then current amount of taxes and assessments assigned under all outstanding tax certificates, those proceeds shall be applied as provided in subdivision (b). The amount deposited under this paragraph shall be in lieu of any amount otherwise required pursuant to Chapter 3 (commencing with Section 4701) of Part 8.",
    "(2) Any amount on deposit in the Tax Certificate Redemption Fund shall be invested at the direction of the county treasurer as required by law. All interest earned on the Tax Certificate Redemption Fund shall be paid to the county.",
    "(b) The balance of the proceeds shall be applied as follows:",
    "(1) Except as provided in paragraph (2), the balance shall be distributed in the same manner as amounts received from the collection of taxes and assessments and costs, fees, penalties, and other amounts related thereto.",
    "(2) In the case of a county that has elected the alternative procedure for the distribution of property tax levies pursuant to Chapter 3 (commencing with Section 4701) of Part 8 of Division 1, the balance shall be distributed to the county general fund."]
  -- CA:4528@RTC4528.199717138
  | .ca4528 =>
    ["(a) (1) The tax collector may sell tax certificates by any form of public or private sale, including, but not limited to, an auction, a negotiated sale, or a bulk sale. Except as provided in subdivision (c), the price received for a tax certificate shall not be less than the amount of taxes and assessments being assigned thereby. Prior to any sale of any tax certificates, the tax collector shall do all of the following:",
    "(A) Determine the size of the offering and the parcels to be included in the sale.",
    "(B) Determine the fees necessary to conduct the sale and maintain adequate tax certificate records.",
    "(C) Establish rules and procedures for the making of offers on any tax certificate.",
    "(D) Publish the determinations, fees, rules, and procedures described in this paragraph.",
    "(E) Make these determinations, fees, rules, and procedures available to any person upon request.",
    "(2) The tax collector has the right to accept or reject any or all bids in his or her sole discretion, subject to the determinations, fees, rules, and procedures described in paragraph (1).",
    "(b) Except as provided in subdivision (c), the tax collector may not sell a tax certificate if any of the following apply:",
    "(1) The parcel is not on the secured roll or supplemental roll.",
    "(2) The parcel is owned by a governmental agency.",
    "(3) The total amount of taxes and assessments to be assigned thereby is less than one hundred dollars ($100), unless the parcel is included in a bulk sale.",
    "(4) The parcel has a recorded public notice concerning pollution or contamination to the degree that the parcel poses a public health concern or environmental hazard.",
    "(5) The parcel was subject to a proceeding in federal bankruptcy court prior to the sale of the tax certificate.",
    "(6) The parcel was subject to any condemnation proceedings prior to the sale of the tax certificate.",
    "(c) Notwithstanding subdivisions (a) and (b), the tax collector may sell or resell tax certificates for parcels described in paragraphs (3), (4), (5), and (6) of subdivision (b), any certificate subject to the Sailors and Soldiers Relief Act, and for parcels described in paragraph (5) of subdivision (a) of Section 4527, at a discount, in accordance with the determinations, fees, rules, and procedures published by the tax collector.",
    "(d) If, pursuant to Section 4521, the tax collector is required to offer for sale a tax certificate for which there exists an outstanding tax certificate for the assignment of taxes and assessments for a previous year, until the date occurring six months after the date specified in Section 4521, the tax collector shall offer to sell the tax certificate to the holder of the outstanding tax certificate. The tax collector shall notify the holder of the outstanding tax certificate by certified mail of the default requiring the issuance of an additional tax certificate with respect to the same parcel, and of the tax certificate holder’s right, until the date one month after the receipt of this notice, to purchase the additional certificate on the same terms as the outstanding certificate. In addition, the holder of the outstanding tax certificate shall have the right of first refusal to purchase the tax certificate with respect to the same parcel at the highest bid amount until all tax certificates with respect to that parcel are redeemed or canceled. During the six-month period, at the option of the holder of the most recently issued outstanding tax certificate, the tax collector shall sell the tax certificate to the holder of the outstanding tax certificate on the same terms as that outstanding tax certificate."]
  -- CA:4524@RTC4524.19966996
  | .ca4524 =>
    ["(a) Upon the receipt by the tax collector of the entire amount of the taxes, assessments, and assigned penalties assigned by a tax certificate, the tax collector shall pay that amount to the holder of the tax certificate, cancel the tax certificate, and enter the fact of the cancellation in the tax certificate record opposite the entry of the sale of the tax certificate. The tax collector shall make the payments from amounts it receives of those taxes, assessments, and assigned penalties, whether those amounts are received by the tax collector by payment of those amounts, by redemption pursuant to Part 7 (commencing with Section 4101), by sale of the parcel pursuant to Chapter 2 (commencing with Section 3436) of Part 6, or otherwise.",
    "(b) If, pursuant to Section 2636, 2708, 2772, or 4143 or otherwise, the tax collector receives only an installment or portion of the amounts in respect of the taxes, assessments, and assigned penalties (or interest in the case of an installment plan of redemption) assigned by a tax certificate, the tax collector shall pay that amount to the holder of the tax certificate and make a corresponding adjustment to the amounts set forth in the tax certificate and the tax certificate record.",
    "(c) If, pursuant to Chapter 3 (commencing with Section 2801) of Part 5 or Chapter 2 (commencing with Section 4131) of Part 7, part of an assessment of tax on a parcel specified in a tax certificate is paid or redeemed, the tax collector shall pay to the holder of the tax certificate that portion of the payments relating to the amounts assigned under the tax certificate and shall adjust the information in the tax certificate and the tax certificate record accordingly.",
    "(d) Any amount collected shall be first applied to the oldest outstanding certificate. The taxpayer shall still be considered delinquent with respect to any unredeemed certificate on that property.",
    "(e) Notwithstanding any other provision of law, any partial payment with respect to a tax certificate, including annual payments from installment plan of redemption, shall be applied to the monthly penalty (or interest in the case of an installment plan of redemption) amount first.",
    "(f) This section shall apply notwithstanding any other provision of Chapter 1C (commencing with Section 4656) or Chapter 1.3 (commencing with Section 4671) of Part 8 or any other provision of this code to the contrary."]
  -- CA:4531@RTC4531.199669910
  | .ca4531 =>
    ["(a) A holder of a tax certificate may apply to the tax collector for a duplicate certificate if the original certificate has been lost or destroyed. The tax certificate holder shall give an affidavit to the tax collector stating that the affiant is the owner of the tax certificate and that the tax certificate was lost or destroyed. The tax certificate holder shall pay a fee for the issuance of the duplicated tax certificate in an amount as determined by the tax collector.",
    "(b) The tax collector shall issue a duplicate tax certificate, and shall plainly mark or stamp that tax certificate as a duplicate, and enter the fact of the duplicate in the tax certificate record opposite the entry of the sale for which the lost or destroyed tax certificate was issued. He or she shall enter in the same place a notation of the alleged loss or destruction, whether or not the duplicate certificate is issued."]
  -- CA:4527@RTC4527.19966998
  | .ca4527 =>
    ["(a) The tax collector shall pay to the holder of a tax certificate, from amounts on deposit in the Tax Certificate Redemption Fund, an amount equal to the purchase price of the tax certificate, together with interest thereon at a rate equal to the rate the county would have to pay on any refund to a taxpayer for the same fiscal year, that rate to be applied to all amounts paid with respect to the certificate from the date of the sale of the tax certificate, and shall cancel the tax certificate if any of the following occur:",
    "(1) The taxes and assessments assigned by the tax certificate had been paid prior to the sale of the tax certificate.",
    "(2) After the sale of the tax certificate, the taxes and assessments assigned by the tax certificate are canceled for any reason other than the payment of the taxes and assessments.",
    "(3) The lien on the parcel specified in the tax certificate is removed, other than pursuant to Section 2195 or 4105.2, or by order of the federal bankruptcy court, prior to the time the holder of the tax certificate has received all amounts due under the tax certificate.",
    "(4) The parcel specified in the tax certificate is deeded to a taxing agency pursuant to Chapter 8 (commencing with Section 3771) of Part 6.",
    "(5) Upon the request of the holder of the tax certificate, when there has been a violation of Section 3441 with respect to the parcel specified in the tax certificate.",
    "(b) Promptly after obtaining knowledge of any occurrence described in subdivision (a), the tax collector shall notify, in writing, the holder of the applicable tax certificate.",
    "(c) If the delinquency penalty assigned by a tax certificate is canceled pursuant to Section 2610.5 or Section 4985.2, or for any other reason other than the payment in full of the penalty, then, at the option of the holder of the tax certificate, the tax collector shall, from amounts on deposit in the tax certificate redemption fund, do either of the following:",
    "(1) Pay to the holder of the tax certificate an amount equal to the purchase price of the tax certificate, together with interest thereon at a rate equal to the rate the county would have to pay on any refund to a taxpayer for the same fiscal year, that rate to be applied to all amounts paid in respect of the certificate from the date of the sale of the tax certificate, and cancel the tax certificate.",
    "(2) Pay to the holder of the tax certificate an amount equal to the difference between the purchase price of the tax certificate and the total amount of taxes and assessments assigned by the tax certificate, together with interest on that amount at a rate equal to the rate the county would have to pay on any refund to a taxpayer for the same fiscal year, that rate to be applied to all amounts paid in respect of the certificate from the date of the sale of the tax certificate, and adjust the information contained in the tax certificate and the tax certificate record accordingly.",
    "(d) If a redemption certificate is issued pursuant to Section 4105.2 with respect to a parcel specified in a tax certificate, and all amounts assigned under the tax certificate, including, without limitation, amounts due under Section 4103, are not paid to the holder of the tax certificate, the tax collector shall immediately pay to the holder of the tax certificate, from amounts on deposit in the Tax Certificate Redemption Fund, any amount so assigned but not paid.",
    "(e) The tax collector may use amounts on deposit in the Tax Certificate Redemption Fund to make the payments permitted under Sections 3729, 3731, 4920, and 5103."]
  -- CA:4651@RTC4651.1951430
  | .ca4651 =>
    ["Unless the context otherwise requires, as used in this part, “fund” includes:",
    "(a) A revenue district.",
    "(b) A taxing agency.",
    "(c) Annual installments of assessments charged on the roll."]
  -- CA:4653.7@RTC4653.7.1983122430
  | .ca4653x7 =>
    ["Amounts paid as penalties for failure to provide change-in-ownership statements shall be distributed to the county general fund.",
    "This section shall also apply to those penalties when collected from entries on the unsecured roll."]
  -- CA:4656.4@RTC4656.4.199252333
  | .ca4656x4 =>
    ["Amounts collected as the cost for preparing the delinquent list shall be distributed to the county general fund. When authorized by the board of supervisors, those amounts shall be distributed to a restricted county fund to be allocated only for the following purposes:",
    "(a) Updating and improving information with respect to delinquent taxes.",
    "(b) Redemption systems.",
    "(c) Monthly settlements with the auditor pursuant to Section 4108.",
    "(d) The collection of taxes by the tax collector."]
  -- CA:4672.1@RTC4672.1.200440711
  | .ca4672x1 =>
    ["(a) There shall be distributed to the county general fund to reimburse the county for the cost of conducting the sale, one hundred fifty dollars ($150) for all or any portion of each separately valued parcel of real property subject to a power of sale pursuant to Section 3691 and sold to private parties or to a taxing agency.",
    "(b) The one hundred fifty dollars ($150) required to be distributed pursuant to subdivision (a), shall be paid from the total proceeds of the sale only after satisfaction of the amount specified in Section 4672. If the amount of proceeds from the sale is insufficient, the one hundred fifty dollars ($150) shall be reduced accordingly."]
  -- CA:4672@RTC4672.200440710
  | .ca4672 =>
    ["(a) There shall be distributed to the State of California, to be placed in the General Fund, one dollar and fifty cents ($1.50) for all or any portion of each separately valued parcel of real property that is both subject to a power of sale pursuant to Section 3691 and sold to private parties or to a taxing agency.",
    "(b) The one dollar and fifty cents ($1.50) required to be distributed, pursuant to subdivision (a), shall be paid from the total proceeds of the sale. If the total amount of proceeds from the sale is insufficient, the one dollar and fifty cents ($1.50) shall be reduced accordingly."]
  -- CA:4672.3@RTC4672.3.20112084
  | .ca4672x3 =>
    ["(a) To reimburse the county for the costs of a personal contact, there shall be distributed to the tax collector a sum equal to the total amount of the actual and reasonable costs incurred by the tax collector in conducting the personal contact pursuant to Section 3704.7, for all or any portion of each separately valued parcel of real property subject to a power of sale and sold to private parties or a taxing agency.",
    "(b) The amount of the costs shall be paid from the total amount to be distributed from the sold property, after satisfaction of the amount specified in Section 4672. If, after satisfaction of the amount specified in Section 4672, there is insufficient funds to pay the costs specified in subdivision (a), the costs shall be reduced accordingly."]
  -- CA:4673.1@RTC4673.1.201470325
  | .ca4673x1 =>
    ["After satisfaction of the amount specified in Sections 4672, 4672.1, and 4673, the proceeds shall be distributed as follows:",
    "(a) An amount of the proceeds up to but no greater than the amount required, at the time of sale, to redeem the property from tax default, the outstanding balance of any property tax postponement loan, and the sale to any taxing agency entitled to share in the proceeds shall be distributed as follows:",
    "(1) A pro rata share shall be distributed to each assessment fund in an amount bearing the same proportion as the assessment due each fund bears to the total amount of taxes and assessments necessary to redeem the property at the time of sale.",
    "(2) After distributing the proceeds according to paragraph (1), a pro rata share shall be distributed to each tax fund in an amount bearing the same proportion to the balance remaining as the tax rate for each fund bears to the total tax rate applicable to the property for the fiscal year preceding that in which the property was sold.",
    "(3) The remaining balance of the proceeds to be distributed under this section after distributing the proceeds according to paragraphs (1) and (2) shall be distributed to the state controller for the outstanding balance of any property tax postponement loan.",
    "(b) After satisfaction of the amounts specified in subdivision (a), an amount of the proceeds necessary to satisfy current taxes and assessments and applicable penalties and costs thereon for the fiscal year in which the tax sale is held shall be distributed as provided in Chapter 1a (commencing with Section 4653) of this part. Current taxes and assessments referred to herein include taxes and assessments which would have been levied on the property if the property were not tax-deeded to any taxing agency and remains subject to sale by, or redemption from, the taxing agency.",
    "(c) For purposes of this section, the “outstanding balance of any property tax postponement loan” is the sum of the following:",
    "(1) The tax payments made by the State Controller’s office on behalf of the claimant in the Property Tax Postponement Program.",
    "(2) Accrued interest pursuant to Section 16183 of the Government Code, subject to Sections 20644 and 20644.5.",
    "(3) Other associated fees and penalties as deemed appropriate by law.",
    "(4) Less any payments already made on the property tax postponement loan."]
  -- CA:4675.1@RTC4675.1.1978164
  | .ca4675x1 =>
    ["The board of supervisors of any county may, by resolution, authorize any county officers to perform on its behalf any act required or authorized to be performed by the board of supervisors under Section 4675.",
    "The resolution shall enumerate the section, or those portions of the section, to which the authorization is to apply, and shall specify administrative rules and procedures concerning any act performed under the authorization.",
    "The resolution shall require that the county auditor record each act performed under the authorization.",
    "The resolution may provide for review by the board of supervisors of any act performed under the authorization, or for periodic reports to the board of supervisors of any or all acts performed under the authorization, or both."]
  -- CA:4675@RTC4675.20241232
  | .ca4675 =>
    ["(a) (1) Any party of interest in the property may file with the county a claim for the excess proceeds, in proportion to that person’s interest held with others of equal priority in the property at the time of sale, at any time prior to the expiration of one year following the recordation of the tax collector’s deed to the purchaser.",
    "(2) The claim shall be postmarked on or before the one-year expiration date to be considered timely. The claim shall be deposited in the United States mail in a sealed envelope, properly addressed with the required postage, or deposited for shipment, with an independent delivery service that is an Internal Revenue Service designated delivery service or that has been approved by the tax collector, in a sealed envelope or package, properly addressed with the required fee prepaid. The claim shall be deemed received on the date shown by the post office cancellation mark stamped upon the envelope containing the claim, or on the independent delivery service shipment date shown on the packing slip or air bill attached to the outside of the envelope or package containing the claim. If a claim deposited in the United States mail does not contain an official postmark, the date of filing shall be the date received by the county treasurer-tax collector’s office.",
    "(b) After the property has been sold, a party of interest in the property at the time of the sale may assign their right to claim the excess proceeds only by a dated, written instrument that explicitly states that the right to claim the excess proceeds is being assigned, and only after each party to the proposed assignment has disclosed to each other party to the proposed assignment all facts of which that party is aware relating to the value of the right that is being assigned. Any attempted assignment that does not comply with these requirements shall have no effect. This subdivision applies only with respect to assignments on or after the effective date of this subdivision.",
    "(c) Any person or entity who in any way acts on behalf of, or in place of, any party of interest with respect to filing a claim for any excess proceeds shall submit proof with the claim that the amount and source of excess proceeds have been disclosed to the party of interest and that the party of interest has been advised of their right to file a claim for the excess proceeds on their own behalf directly with the county at no cost.",
    "(d) The claims shall contain any information and proof deemed necessary by the board of supervisors to establish the claimant’s rights to all or any portion of the excess proceeds.",
    "(e) (1) Except as provided in paragraph (2), no sooner than one year following the recordation of the tax collector’s deed to the purchaser, and if the excess proceeds have been claimed by any party of interest as provided herein, the excess proceeds shall be distributed on order of the board of supervisors to the parties of interest who have claimed the excess proceeds in the order of priority set forth in subdivisions (a) and (b). For the purposes of this article, parties of interest and their order of priority are:",
    "(A) First, lienholders of record prior to the recordation of the tax deed to the purchaser in the order of their priority.",
    "(B) Second, any person with title of record to all or any portion of the property prior to the recordation of the tax deed to the purchaser.",
    "(2) (A) Notwithstanding paragraph (1), if the board of supervisors has been petitioned to rescind the tax sale pursuant to Section 3731, any excess proceeds shall not be distributed to the parties of interest as provided by paragraph (1) sooner than one year following the date the board of supervisors determines the tax sale should not be rescinded, and only if the person who petitioned the board of supervisors pursuant to Section 3731 has not commenced a proceeding in court pursuant to Section 3725.",
    "(B) If a proceeding has been commenced in a court pursuant to Section 3725, any excess proceeds shall not be distributed to the parties of interest as provided by paragraph (1) until a final court order is issued.",
    "(f) In the event that a person with title of record is deceased at the time of the distribution of the excess proceeds, the heirs may submit an affidavit pursuant to Chapter 3 (commencing with Section 13100) of Part 1 of Division 8 of the Probate Code, to support their claim for excess proceeds.",
    "(g) Any action or proceeding to review the decision of the board of supervisors, or the county officer to whom the board delegated authority pursuant to Section 4675.1, to accept or deny the claim shall be commenced within 90 days after the date of that decision of the board of supervisors or the county officer."]
  -- CA:4676@RTC4676.20113527
  | .ca4676 =>
    ["(a) When excess proceeds from the sale of tax-defaulted property exceed one hundred fifty dollars ($150), the county shall provide notice of the right to claim the excess proceeds, as provided in this section.",
    "(b) No later than 90 days after the sale of the property, the county shall mail written notice of the right to claim excess proceeds to the last known mailing address of parties of interest, as defined in Section 4675. The county shall make a reasonable effort to obtain the name and last known mailing address of parties of interest.",
    "(c) If the last known address of a party of interest cannot be obtained, the county shall publish notice of the right to claim excess proceeds in a newspaper of general circulation in the county. Publication is not required if the cost to publish is equal to or greater than the amount of the excess proceeds. The notice shall be published once a week for three successive weeks and shall commence no later than 90 days after the sale of the property.",
    "(d) The cost of obtaining the name and last known mailing address of parties of interest and of mailing or publishing the notices required under this section shall be deducted from the excess proceeds and shall be distributed to the county general fund."]
  -- CA:4701@RTC4701.19985282
  | .ca4701 =>
    ["(a) The Legislature hereby finds and declares that it is the purpose of this chapter to provide an alternative procedure for the distribution of property tax levies on the secured roll made by counties on their own behalf or as the tax-levying and tax-collecting agency for other political subdivisions. The Legislature further finds and declares that the object of this alternative procedure is to simplify the tax-levying and tax-apportioning process and to increase flexibility in the use of available cash resources.",
    "(b) For purposes of this chapter only, the term “secured roll” may include the supplemental property tax roll as described in Chapter 3.5 (commencing with Section 75) of Part 0.5 of Division 1."]
  -- CA:4702@RTC4702.199411667
  | .ca4702 =>
    ["(a) The procedure authorized by this chapter may be placed in effect in any county by resolution of the board of supervisors of that county adopted not later than July 15th of the fiscal year for which it is to first apply and shall thereafter remain in effect unless the board orders its discontinuance or unless, prior to the commencement of any subsequent fiscal year, the board receives a petition for its discontinuance joined in by resolutions duly adopted by the governing boards of not less than two-thirds of the participating revenue districts in the county, in which event the board shall order discontinuance of the procedure effective at the commencement of the subsequent fiscal year.",
    "(b) Notwithstanding subdivision (a), for the 1993–94 and 1994–95 fiscal years only, the procedure authorized by this chapter may be placed in effect in any county by resolution of the board of supervisors of that county adopted not later than October 15 of the relevant fiscal year, and shall remain in effect unless otherwise discontinued in accordance with the provisions of this chapter."]
  -- CA:4702.5@RTC4702.5.1959482
  | .ca4702x5 =>
    ["In any county electing to follow the procedure authorized by this chapter the board of supervisors by resolution as specified in Section 4702 may extend, or discontinue, these procedures to assessments that are entered on the secured tax roll for the current year.",
    "Upon adoption, assessments shall be apportioned in the same manner that taxes are apportioned under this chapter."]
  -- CA:4703@RTC4703.19959145
  | .ca4703 =>
    ["In each county that elects to adopt the procedure authorized by this chapter there is hereby created a tax losses reserve fund.",
    "(a) The tax losses reserve fund shall be used exclusively, as hereinafter provided, to cover losses that may occur in the amount of tax liens as a result of special sales of tax-defaulted property. Whenever in any year the amount of the tax losses reserve fund has reached an amount equivalent to 1 percent of the total of all taxes and assessments levied on the secured roll for that year for participating entities in the county, the amounts hereinafter authorized to be credited to that fund may, for the remainder of that year, be credited to the county general fund.",
    "(b) The auditor and treasurer shall keep apportioned tax resources accounts in a manner that the balance of amounts apportioned to funds on an accrual basis shall be known by both officers. In addition, the auditor shall keep secured taxes receivable accounts in a manner as to establish accountability for the amounts receivable on the secured tax rolls. Secured tax rolls, as used in this chapter, include delinquent rolls prescribed by Section 2627."]
  -- CA:4703.2@RTC4703.2.19959146
  | .ca4703x2 =>
    ["(a) In any county electing to follow the procedure authorized by this chapter, the board of supervisors may, by October 31 of any fiscal year, on the recommendation of the county auditor, adopt a resolution electing to be governed by this section rather than the provisions of Section 4703. Upon adoption, a copy of this resolution shall be filed with the county auditor, the county treasurer, and the county tax collector. Except as otherwise provided in this subdivision, this election shall remain in effect each fiscal year unless the board of supervisors adopts another resolution by October 31 of a fiscal year electing to be governed instead by Section 4703. For the 1993–94 fiscal year only, the election to be governed by this section rather than Section 4703 may be made no later than January 15, 1994. For the 1994–95 fiscal year only, an election to be governed by this section rather than Section 4703 may be rescinded, upon the recommendation of the county auditor, by a resolution electing governance under Section 4703 that is adopted by the board of supervisors on any date during that fiscal year.",
    "(b) In each county that elects to adopt the procedure authorized by this chapter and elects to be governed by this section rather than Section 4703 there shall be created a tax losses reserve fund.",
    "(c) The tax losses reserve fund shall be used exclusively, as hereinafter provided, to cover losses that may occur in the amount of tax liens as a result of special sales of tax-defaulted property. In a county electing to be subject to this section rather than Section 4703, the tax losses reserve fund shall be maintained at not less than 25 percent of the total delinquent secured taxes and assessments for participating entities in the county as calculated at the end of the fiscal year. At the end of the fiscal year, amounts in the tax losses reserve fund that are in excess of 25 percent of the total delinquent secured taxes and assessments for participating entities in the county may be credited to the county general fund.",
    "(d) The auditor and treasurer shall keep apportioned tax resources accounts in such a manner that the balance of amounts apportioned to funds on an accrual basis shall be known by both officers. In addition, the auditor shall keep secured taxes receivable accounts in such a manner as to establish accountability for the amounts receivable on the secured tax rolls. Secured tax rolls as used in this chapter include delinquent rolls prescribed by Section 2627."]
  -- CA:4705@RTC4705.19942935
  | .ca4705 =>
    ["(a) Upon completion of the tax roll as prescribed by Section 2152, the county auditor shall determine the total amount of taxes actually extended thereon for each fund for which a tax levy has been included. The amount so determined for each fund shall forthwith be apportioned to the credit of those funds on the accounts of the county auditor and county treasurer and the total thereof shall be entered on the apportioned tax resources accounts of both officers.",
    "(b) Assessments entered on the secured tax roll shall be apportioned in the same manner if the board of supervisors has extended these procedures to assessments under Section 4702.5.",
    "(c) Upon completion of the tax roll the auditor shall record the total amount due on the secured taxes receivable accounts.",
    "(d) The board of supervisors shall provide which moneys in the county treasury, including but not limited to those credited to the tax losses reserve, shall be available to be drawn on to the extent of the amount of uncollected taxes credited to each fund for which a tax levy has been included, and those moneys may thereafter be drawn against in an amount not to exceed the amount of uncollected taxes credited to each fund for which a tax levy has been included in the same manner as if the amount credited had been collected. To the extent that moneys are so expended for a fund in advance of receipt of tax revenue therefor, the tax revenue may not be expended upon receipt. Moneys in the amount credited to the tax losses reserve, as well as tax revenues actually received for funds to the extent moneys have been expended therefor in advance of receipt, shall be available in the county treasury for payment for the same purposes and in the same amounts as the money advance was available prior to being advanced; provided however, that if the moneys so advanced were derived from the proceeds of the sale of bonds, including notes, certificates of participation, or other instruments evidencing indebtedness, authorized pursuant to subdivision (e) or otherwise permitted by law, or the investment of those amounts, then tax revenues actually received, including delinquent penalties, shall be used for the repayment of the bonds or the replenishment of any reserve fund for these bonds, or both.",
    "(e) Any county that has elected to adopt the procedure authorized by this chapter is hereby authorized, in addition to any other financing permitted by law, to fund the procedure by the issuance of bonds payable from any delinquent taxes, assessments, and delinquent penalties in accordance with Chapter 6.6 (commencing with Section 54773) of Part 1 of Division 2 of Title 5 of the Government Code. Once the procedure authorized by this chapter is adopted, the obligation of the county to fund the procedure is an obligation imposed by law."]
  -- CA:4709@RTC4709.198531675
  | .ca4709 =>
    ["Upon completion of the delinquent roll as prescribed by Section 2627, the auditor shall verify the total thereof against his or her accounts. The auditor shall similarly verify against his or her accounts the total of the list of tax-defaulted property furnished him or her after the declaration date by the tax collector as prescribed by Section 3442.",
    "The auditor shall adjust the secured taxes receivable accounts for the total amount of any adjustments on the secured tax rolls for delinquent penalties and costs which are no longer receivable as of the sale date under Section 4102."]
  -- CA:4708@RTC4708.1959482
  | .ca4708 =>
    ["Amounts received on the secured tax roll for the current year shall be distributed on the accounts of the auditor and treasurer as follows:",
    "(a) Any amounts levied but not apportioned to funds in the manner authorized by this chapter shall be distributed to the funds for which levied as prescribed in Chapter 1a of this part.",
    "(b) Any amounts which were apportioned to funds at the time of the levy in the manner authorized by this chapter shall be distributed to the apportioned tax resources accounts.",
    "(c) Amounts collected as costs shall be distributed to the county general fund.",
    "(d) Amounts collected as delinquent penalties shall be distributed to the tax losses reserve fund.",
    "The auditor shall record the total secured tax roll collections on his secured taxes receivable accounts."]
  -- CA:4710@RTC4710.199552712
  | .ca4710 =>
    ["After apportionment to the state of the amounts prescribed by Section 4656.5, amounts received for the redemption of tax-defaulted property shall be distributed as follows:",
    "(a) Any amounts levied but not apportioned to funds at the time of levy in the manner authorized by this chapter and any redemption penalties collected on those amounts shall be distributed to funds as prescribed in Chapter 1c (commencing with Section 4656), except that assessments not apportioned previously shall be distributed to the funds for which levied.",
    "(b) Any amounts which were apportioned to funds at the time of the levy in the manner authorized by this chapter shall be distributed to the apportioned tax resources accounts. The pro rata of redemption penalties or interest collected on any amounts levied but not apportioned to funds at the time of levy shall be distributed to the respective funds and the balance of redemption penalties or interest together with delinquency penalties shall be apportioned to the tax losses reserve fund.",
    "(c) Amounts collected as costs shall be distributed to a restricted county fund to be allocated only for the following purposes:",
    "(1) Updating and improving information with respect to delinquent taxes.",
    "(2) Redemption systems.",
    "(3) Monthly settlements with the auditor pursuant to Section 4108.",
    "(4) The collection of taxes by the tax collector.",
    "The total amount collected on the secured tax roll shall be entered on the secured taxes receivable accounts."]
  -- CA:4711@RTC4711.198531677
  | .ca4711 =>
    ["The proceeds of the sale of tax-defaulted property deposited in the delinquent tax sale trust fund shall be distributed as provided in Chapter 1.3 (commencing with Section 4671). However, the taxes and assessments which constitute the amounts required to redeem the tax-defaulted property shall, for the purposes of this chapter, be distributed as follows:",
    "(a) The amount available for distribution shall be prorated on the basis of those taxes and assessments between apportioned levies and unapportioned levies.",
    "(b) The pro rata share for unapportioned levies shall be prorated between the amount of tax levies and the amount of assessment levies. The pro rata share for unapportioned tax levies shall be distributed to funds on the basis prescribed in Chapter 1.3 (commencing with Section 4671). The pro rata share for unapportioned assessment levies shall be distributed to the assessment funds on the basis prescribed in subdivision (a) of Section 4710.",
    "(c) The pro rata share for apportioned levies shall be distributed to the tax losses reserve fund.",
    "The amount canceled by the sale shall be entered on the secured taxes receivable accounts. Any canceled amounts which were apportioned at the time of levy in the manner authorized by this chapter shall be entered on the apportioned tax resources accounts, and this cancellation shall be borne by the tax losses reserve fund."]
  -- CA:4717@RTC4717.20192585
  | .ca4717 =>
    ["(a) If a tax payment which is insufficient to cover the amount of taxes due and payable is received by the tax collector of a county that has elected to follow the procedure authorized by this chapter, the tax collector shall place the tax payment in a trust fund and immediately notify the taxpayer of the deficiency.",
    "(b) In the case of a deficiency in the payment of secured taxes, the taxpayer may pay the balance due until the date on which the property becomes tax defaulted by operation of law. If payment of the balance due is not received on or before that date, the insufficient payment shall be returned to the taxpayer, and shall become tax defaulted in the usual manner as provided in this code.",
    "(c) In the case of a deficiency in the payment of unsecured taxes, the taxpayer may pay the balance due within six months after the date of the insufficient payment. If payment of the balance due is not made within that time, the tax collector or other officer collecting unsecured taxes shall credit the amount of the insufficient payment on the unsecured roll.",
    "(d) If payment of the balance due is made within the time specified in this section, any delinquent penalty which attaches by operation of law shall be computed only upon the additional amount required to bring the payment to a nondelinquent status.",
    "(e) The county auditor shall make the necessary adjustments in the tax rolls and in the tax and penalty charges.",
    "(f) The tax collector may accept payments which are within twenty dollars ($20) of the tax due as payment in full. The auditor or controller shall prescribe methods for accounting and adjusting their accounts in this matter.",
    "(g) The provisions of this section shall become effective in any county when authorized by resolution adopted by majority vote of the board of supervisors of the county."]
  -- CA:4804@RTC4804.1969130
  | .ca4804 =>
    ["The board of supervisors of any county may, by resolution, authorize the county administrative officer, or the county legal advisor, or the county auditor, or any other county officer, or a specified group of any county officers acting as a committee, to perform in its behalf any act required or authorized to be performed by the board of supervisors under this part, if such act is not imposed upon the board of supervisors by the Constitution.",
    "The resolution may, at the request of the county legal advisor, provide for a waiver of the requirement for the written consent of the county legal advisor in any act performed under the provisions of this section.",
    "The resolution shall enumerate those sections or subdivisions, or those portions of sections or subdivisions, to which the authorization is to apply, and shall specify administrative rules and procedures concerning any act performed under the authorization.",
    "The resolution shall require that the county auditor record each act performed under the authorization.",
    "The resolution may provide for review by the board of supervisors of any act performed under the authorization, or for periodic reports to the board of supervisors of any or all acts performed under the authorization, or both."]
  -- CA:4806@RTC4806.1939159
  | .ca4806 =>
    ["No refund shall be made under Chapter 5 of this part, nor shall any action be hereafter commenced nor shall any action heretofore commenced be further prosecuted for the recovery, of any tax voluntarily paid which was levied prior to January 1, 1939, claimed to be erroneous or illegal, by reason of errors, omissions or illegalities in preparing, transmitting, computing, determining or fixing the budget or the tax rate or rates of any county, city and county, school district, municipal corporation or other public corporation, or political subdivision, in any case in which the taxes collected from such erroneous or illegal levy have been applied in the next or any succeeding fiscal year to reduce the tax levy for such year, or have been expended, appropriated, or applied for a public purpose.",
    "For the purposes of this section, the mere payment of a tax under protest shall not be deemed to constitute such payment an involuntary payment."]
  -- CA:4808@RTC4808.19815501
  | .ca4808 =>
    ["Notwithstanding any provision of law to the contrary, any taxpayer may, no later than 30 days after the delinquency date of a property tax bill or any installment thereof, seek declaratory relief in the superior court in the county in which the property is located alleging that the locally assessed property taxes have been illegally or unconstitutionally assessed or collected or are to be so assessed or collected.",
    "Any action alleging an illegal or unconstitutional method of valuation or similar matter shall name as respondent the assessor of the county in which the property is located. An action alleging an unconstitutional or illegal tax rate shall name as respondent the auditor-controller of such county. In the event the action involves the validity of a rule or regulation adopted by the State Board of Equalization, the board shall be named as a respondent. The relief granted pursuant to this section shall be limited to a declaration that the taxes assessed or collected or to be assessed or collected are unconstitutional or otherwise legally invalid.",
    "This section shall not be interpreted to allow a taxpayer to postpone payment of property taxes pending the decision of the court. All assessment and collection provisions of this division shall continue to apply to properties affected by this section.",
    "This section shall be applicable only in instances where the alleged illegal or unconstitutional assessment or collection occurs as the direct result of a change in administrative regulations or statutory or constitutional law that became effective not more than 12 months prior to the date the action is initiated by the taxpayer.",
    "The procedure for obtaining a declaratory relief judgment under this section shall be the same as that used to obtain a writ of mandate."]
  -- CA:4831@RTC4831.201135118
  | .ca4831 =>
    ["Incorrect entries on a roll may be corrected under this article as follows:",
    "(a) (1) Any error or omission not involving the exercise of assessor value judgment may be corrected within four years after the making of the assessment being corrected.",
    "(2) Notwithstanding paragraph (1), the four-year limit shall not apply to escape assessments caused by the assessee’s failure to report the information required by Article 2 (commencing with Section 441) of Chapter 3 of Part 2.",
    "(b) Any error or omission not involving the exercise of assessor value judgment that is discovered as a result of any audit may be corrected within six months after the completion of the audit.",
    "(c) Any error or omission involving the exercise of assessor value judgment that arises solely from a failure to reflect a decline in the taxable value of real property, floating homes subject to taxation pursuant to Section 229, and manufactured homes subject to taxation under Part 13 (commencing with Section 5800), as required by paragraph (2) of subdivision (a) of Section 51 shall only be corrected within one year after the making of the assessment that is being corrected.",
    "(d) Taxes that are not a lien or charge on the property assessed may be transferred from the secured roll to the unsecured roll of the corresponding year by the county auditor. These taxes shall be collected in the same manner as other delinquent taxes on the unsecured roll and shall be subject to delinquent penalties in the same manner as taxes transferred to the unsecured roll under Section 5090. The statute of limitations for the collection of those taxes shall commence to run from the date of transfer."]
  -- CA:4836@RTC4836.20083291
  | .ca4836 =>
    ["(a) If the correction will result in a reduction of an assessment that would entitle the assessee to a refund, the auditor shall either process the refund or notify the assessee in writing of the requirements for obtaining a refund pursuant to Section 5097. The notice shall state that the assessee is entitled to a refund and that a claim for a refund shall be filed, pursuant to Section 5097, within 60 days of the date of the notice. Notwithstanding Section 5097, a claim for a refund shall be deemed timely filed if it is filed within 60 days of the date of the notice.",
    "(b) If the correction will increase the amount of unpaid taxes, the assessor shall notify the assessee of the procedure for obtaining review by the county board under Section 1605 and the procedure for applying for cancellation under Section 4986."]
  -- CA:4836.5@RTC4836.5.199754610
  | .ca4836x5 =>
    ["In the event any correction authorized under this article has the effect of increasing the assessment, the auditor shall apply a tax rate to that increase at whatever tax rate was in existence in the year in which the error was made and shall apply the assessment ratio that was in existence in the year in which the error was made. All increased amounts of taxes shall be entered on the roll prepared or being prepared for the current assessment year and shall thereafter be treated and collected like other taxes on the roll. After the lien date, and with the approval of the tax collector, the increase may be added to the current roll being collected. However, if the correction affects taxes on the secured roll for any year and subsequent to the entry of the original assessment but prior to the date of the correction the real property on which the taxes constitute a lien has been transferred or conveyed to a bona fide purchaser for value or becomes subject to a bona fide encumbrance for value, the increased amount of taxes shall not create, impose or constitute a lien on the real property and shall be entered on the unsecured roll in the name of the assessee at the time the error was made and shall thereafter be treated and collected like other taxes on the roll.",
    "The entry on the unsecured roll shall be followed with “Correction to account or Parcel Number ____ for the 19_–_ assessment year pursuant to Section(s) ____ of the Revenue and Taxation Code.” The foregoing entry may be made on a document separate from the roll if reference is made on the roll to the document wherein the entry is made."]
  -- CA:4838@RTC4838.198531685
  | .ca4838 =>
    ["If the roll of any taxing agency in course of preparation is lost or destroyed because of public calamity and is reconstructed from available data, at any time before the declaration of default the assessor may correct any erroneous assessment. The assessor shall:",
    "(a) Send certified notices of the correction to the tax collector, the auditor, and the Controller.",
    "(b) Enter opposite the description of property on the roll the date and nature of the correction."]
  -- CA:4840@RTC4840.199153241
  | .ca4840 =>
    ["On receipt of satisfactory, verified, written evidence that taxes have been entered on the secured roll as a lien on real property on which they are not legally a lien, the assessor shall transmit the evidence and his or her cancellation to the auditor. On direction of the board of supervisors, the auditor shall cancel the entry as a lien on that real property and reenter such taxes as follows:",
    "(a) If the assessee has real property sufficient, in the assessor’s opinion, to secure the payment of the taxes, as a lien on real property.",
    "(b) Where there is not sufficient real property to secure the taxes:",
    "(1) If it is state-assessed property, on the secured roll.",
    "(2) In all other cases, on the unsecured roll."]
  -- CA:4842@RTC4842.20113528
  | .ca4842 =>
    ["(a) If the error or defect is discovered after the time required for the original publication, the publication may be republished within 60 days of the original time period required. The republication shall not adversely affect the right of a taxpayer, assessee, or other private party in a material way.",
    "(b) The republication shall be made for not less than one week."]
  -- CA:4833.1@RTC4833.1.19948562
  | .ca4833x1 =>
    ["(a) Notwithstanding Section 2610.5, in the case of corrections made to the roll pursuant to Section 1646.1, where a taxpayer has failed to pay an amount of tax computed upon assessed value that is the subject of a pending assessment appeal, the relief from penalties shall apply only to the difference between the county board’s final determination of value and the value on the assessment roll for the fiscal year covered by the application. For purposes of this section, “county board” means either a county board of supervisors that meets as a county board of equalization or an assessment appeals board.",
    "(b) The county board shall cause notice of the requirements of this section to be mailed to each taxpayer or to be presented to each taxpayer upon filing an application for reduction in assessment with the county board if that taxpayer will be impacted by the penalty provisions of this section.",
    "(c) For any taxpayer who has paid at least 80 percent of the amount of tax finally determined due by the county board within 60 days of mailing or presentation of the notice prescribed in subdivision (b), the tax collector shall accept payment of the balance of the tax due without penalties or interest.",
    "(d) This section shall apply only to those properties upon which an application for reduction in assessment is pending before the county board on the effective date of the act adding this section or those applications for reduction in assessment that are filed with the county board after the effective date of the act adding this section.",
    "(e) This section shall only become operative if the board of supervisors of a county, with the approval of the county’s tax collector and the county’s auditor, adopts a resolution or ordinance approving this section."]
  -- CA:4985.3@RTC4985.3.19948563
  | .ca4985x3 =>
    ["(a) Notwithstanding Section 2610.5, in the case of cancellations made to the roll pursuant to Section 1646.1, where a taxpayer has failed to pay an amount of tax computed upon assessed value that is the subject of a pending assessment appeal, the relief from penalties shall apply only to the difference between the county board’s final determination of value and the value on the assessment roll for the fiscal year covered by the application. For purposes of this section, “county board” means either a county board of supervisors that meets as a county board of equalization or an assessment appeals board.",
    "(b) The county board shall cause notice of the requirements of this section to be mailed to each taxpayer or to be presented to each taxpayer upon filing an application for reduction in assessment with the county board if that taxpayer will be impacted by the penalty provisions of this section.",
    "(c) For any taxpayer who has paid at least 80 percent of the amount of tax finally determined due by the county board within 60 days of mailing or presentation of the notice prescribed in subdivision (b), the tax collector shall accept payment of the balance of the tax due without penalties or interest.",
    "(d) This section shall apply only to those properties upon which an application for reduction in assessment is pending before the county board on the effective date of the act adding this section or those applications for reduction in assessment that are filed with the county board after the effective date of the act adding this section.",
    "(e) This section shall only become operative if the board of supervisors of a county, with the approval of the county’s tax collector and the county’s auditor, adopts a resolution or ordinance approving this section."]
  -- CA:4985.5@RTC4985.5.20121612
  | .ca4985x5 =>
    ["(a) Notwithstanding Section 2610.5, in the case of cancellations made to the roll pursuant to Section 1646.1, where a taxpayer has failed to pay an amount of tax computed upon assessed value that is the subject of a pending informal review based upon paragraph (2) of subdivision (a) of Section 51, the relief from penalties shall apply only to the difference between the county assessor’s final determination of value and the value on the assessment roll for the fiscal year covered by the application.",
    "(b) This section shall apply only to those properties upon which an application for an informal review based upon paragraph (2) of subdivision (a) of Section 51 is pending before the county assessor on the effective date of the act adding this section or those applications for an informal review based upon paragraph (2) of subdivision (a) of Section 51 that are filed with the county board after the effective date of the act adding this section.",
    "(c) For any taxpayer that has paid at least 80 percent of the amount of tax finally determined due by the county assessor within 30 days of filing an application for reassessment, the tax collector shall accept payment of the balance of the tax due without penalties or interest.",
    "(d) The county tax collector shall notify all taxpayers that receive a tax bill of the provisions of this section.",
    "(e) This section shall only become operative if the board of supervisors of a county, with the approval of the county’s tax collector and the county’s auditor, adopts a resolution or ordinance approving this section."]
  -- CA:4837.5@RTC4837.5.20251743
  | .ca4837x5 =>
    ["(a) Notwithstanding any other provision of law, taxes due, whether secured or unsecured, on escape assessments for prior fiscal years may be paid over a four-year period at the option of the assessee if: (1) the additional tax is over five hundred dollars ($500), and (2) a written request for installment payment is filed by the assessee with the tax collector prior to the time the second installment of taxes on the secured roll becomes delinquent, or by the last day of the month following the month in which the tax bill is mailed, whichever is later. The tax collector shall include with the property tax bill a notice of the payment provisions of this section. For unsecured taxes, the written request for installment payment shall be filed with the tax collector prior to the date on which those taxes become delinquent.",
    "(b) If payment by installments is requested, 20 percent or more of the tax shall be paid no later than the deadline for filing the written request. The current taxes and prior year taxes with penalties and costs thereon shall be paid with or prior to the initial installment payment. In each succeeding fiscal year, the assessee shall pay, before the delinquency date of the second installment of current taxes on the secured roll, all current year taxes, and a sum at least sufficient to reduce the outstanding balance of the tax by 20 percent of the original amount. In the case of unsecured taxes, the required annual installment shall be paid on or before August 31.",
    "(c) Interest at the rate of three-fourths of 1 percent per month, starting with the month following the date of the deadline for filing the written request, shall be applied to the outstanding balance, on the first day of the month, if the escape or underassessment was due, in whole or in part, to the error, omission, or other fault of the assessee. If the first day of any month falls on a Saturday, Sunday, or legal holiday, the next additional three-fourths of one percent of interest shall be applied to the outstanding balance on the next business day.",
    "(d) No additional penalties shall be charged as long as installment payments are made timely; and, in the case of secured taxes, as long as all payments are made timely, an affidavit regarding the property shall not be published pursuant to Section 3371.",
    "(e) If any installment is not paid timely, or if the property on the secured roll becomes tax defaulted, or if the property changes ownership, or if taxes for the property on the unsecured roll are not paid before becoming delinquent, the balance of the tax remaining to be paid shall immediately become due and payable, and no further installment payments for that escape assessment or correction shall be authorized. The tax collector shall inform the auditor of the defaulted, off-roll installment plan and of the delinquent amount remaining unpaid. With regard to property on the secured roll that has not become tax defaulted, or property on the unsecured roll that has not become delinquent, in the event the payment is missed at the time the second or subsequent installment is due and the assessee or agent of the assessee can, by substantial evidence, convince the tax collector that the payment was not made through any fault of the assessee, the tax collector may reinstate the account upon receipt of a payment in an amount reflecting the installment plus interest under subdivision (c) to the date of reinstatement, provided that the payment is physically received by the tax collector prior to the time the property becomes tax defaulted or prior to June 30 of the current fiscal year, whichever occurs earlier.",
    "(f) The auditor shall add the unpaid balance, plus all penalties and costs thereon, to the current roll, adjust the tax collector’s charge accordingly, and the remaining balance of the tax shall become subject to all of the provisions of this division applicable to delinquent taxes.",
    "(g) The tax collector shall maintain records listing the current status of all the installment accounts authorized under this section. The status of each installment account shall be entered on the current roll and the tax collector may file for record with the county recorder a certificate pursuant to Section 2191.3.",
    "(h) When the installment account is paid in full before 5 p.m. on June 30 of the year in which the account has become defaulted and the tax collector has filed for record a certificate of lien, the tax collector shall also file for record a release of that lien. Where the account is not paid in full until after June 30 of the year in which the account became defaulted, the filings of the certificates of lien and release of lien shall be subject to recording fees charged to the taxpayer.",
    "(i) The tax collector may establish a fee for the actual cost of processing a request to pay escaped assessments in installments.",
    "(j) The taxes due on a property making payments pursuant to an installment plan as provided in this section shall be suspended, shall not be collected, and shall not be considered delinquent until April 10, 2030, for property that is located within a five-mile radius of the center of the Chiquita Canyon Landfill in the County of Los Angeles, provided that, on or before January 7, 2025, all payments required by the plan were timely made."]
  -- CA:4911@RTC4911.20113529
  | .ca4911 =>
    ["(a) If an assessee or agent of the assessee, by mistake, pays the tax on other than the property intended and by substantial evidence convinces the tax collector that the payment was intended for another property, the tax collector shall cancel the credit on the unintended property and transfer the payment to the property intended as prescribed in this article at any time before a guaranty or certificate of title issues respecting the unintended property and before two years have elapsed since the date of payment.",
    "(b) If through no fault of the assessee or agent of the assessee, a tax payment is credited to property other than the property intended and the taxpayer by substantial evidence convinces the tax collector that the payment should have been credited to another property, the tax collector shall cancel the credit on the unintended property and transfer the payment to the property intended as prescribed in this article at any time before a guaranty or certificate of title issues respecting the unintended property and before two years have elapsed since the date of the payment.",
    "(c) If any person mistakenly pays an amount of tax and there is no property of that person in the county to which that payment properly applies, the tax collector shall, by being convinced upon substantial evidence that the payment was a mistake, cancel the payment and return the amount paid to that person, as prescribed in this article at any time before a guaranty or certificate of title issues respecting the unintended property and before two years have elapsed since the date of the payment.",
    "(d) The county shall transfer a payment pursuant to subdivision (a) or return a payment pursuant to subdivision (c) within 60 days of the later of the date of the county verifying that the payment was paid by mistake or the date the payment is not subject to chargeback, dishonor, or reversal, or shall pay interest as prescribed in subdivision (e).",
    "(e) If a refund to an assessee or agent of the assessee is created as a result of subdivision (a) or (c), interest as prescribed by Section 5151 shall not be paid. However, if the refund was not issued within 60 days of the county verification of the refund or credit due, interest shall be paid from the date of verification."]
  -- CA:4911.1@RTC4911.1.20011219
  | .ca4911x1 =>
    ["(a) If through no fault of the assessee or agent of the assessee a tax payment is credited to property other than the property intended and after a guaranty or certificate of title issues respecting the unintended property, the taxpayer by substantial evidence convinces the tax collector that the payment should have been credited to another property, the tax collector shall transfer the payment in full to the property intended, and shall cancel the credit on the unintended property. In the event a transfer of payment is made, the person owning the unintended property immediately before issuance of the guaranty or certificate of title shall be personally liable for the amount so transferred that shall be collected in the manner specified for the collection of taxes on the unsecured roll.",
    "(b) If any person mistakenly pays an amount of tax on a property after a guaranty of certificate of title has been issued and there is no other property of that person in the county to which that payment properly applies, the tax collector shall, upon being convinced upon substantial evidence that the payment was a mistake, cancel the payment and return the amount paid to that person. Upon cancellation of the payment, the person owning the property immediately before issuance of the guaranty or certificate of title shall be personally liable for the subject tax amount, which shall be collected in the matter specified for the collection of taxes on the unsecured tax roll."]
  -- CA:4913@RTC4913.19671365
  | .ca4913 =>
    ["If a credit is canceled on unintended property, the tax collector shall notify the assessee or agent of the assessee of the unintended property by registered mail at his last known address respecting the proposed transfer.",
    "If the credit on the unintended property is canceled and transferred pursuant to Section 4911.1, the tax collector shall inform the person owning the unintended property immediately before issuance of the guaranty or certificate of title that the credit has been canceled and transferred and the person so notified shall be personally liable for the amount so transferred which shall be collected in the manner specified for the collection of taxes on the unsecured roll."]
  -- CA:4920@RTC4920.199669911
  | .ca4920 =>
    ["(a) This article shall be applicable only if all of the requirements of either of the following are met:",
    "(1) (A) By substantial evidence, a redemptioner convinces the tax collector that money paid by him or her in redemption of any property or for the use of any property pursuant to Chapter 3 (commencing with Section 4186) of Part 7 was intended by him or her to be paid in connection with any other property or that the payment was, without his or her fault, credited to unintended property.",
    "(B) The right of redemption has not terminated on the property in connection with which the payment was intended.",
    "(C) Two years have not elapsed since the date of the payment.",
    "(D) Since the date of payment, the property has not been transferred or conveyed to a bona fide purchaser for value or become subject to a bona fide encumbrancer for value.",
    "(2) (A) By substantial evidence, a redemptioner convinces the tax collector that money paid by him or her in redemption of any property or for the use of any property pursuant to Chapter 3 (commencing with Section 4186) of Part 7 was, without his or her fault, credited to unintended property.",
    "(B) The right of redemption has not terminated on the property in connection with which the payment was intended.",
    "(C) Two years have not elapsed since the date of the payment.",
    "(D) Since the date of payment, the property has been transferred or conveyed to a bona fide purchaser for value or become subject to a bona fide encumbrancer for value.",
    "(b) (1) When the requirements of paragraph (1) of subdivision (a) are met, the tax collector shall transfer the payment to the property in connection with which the payment was intended, and in case the payment caused the redemption of the property in connection with which the payment was not intended, cancel the redemption of that property.",
    "(2) When the requirements of paragraph (2) of subdivision (a) are met, the tax collector shall transfer the payment to the property in connection with which the payment was intended to be made, and shall cancel the credit on the unintended property immediately before issuance of the guaranty or certificate shall be personally liable for the amount so transferred which shall be collected in the manner specified for the collection of taxes on the unsecured roll."]
  -- CA:4922@RTC4922.19741101
  | .ca4922 =>
    ["If a credit is canceled on unintended property, the tax collector shall notify the assessee or agent of the assessee of the unintended property by registered mail at his last known address respecting the proposed transfer, or if no address is known, at the county seat. Assessee as used in this section refers to the assessee as shown on the last roll on which the unintended property appears.",
    "If a credit on unintended property is canceled and transferred pursuant to subdivision (b) of Section 4920, the tax collector shall inform the person owning the property immediately before issuance of the guaranty or certificate of title that the credit has been canceled and transferred and the person so notified shall be personally liable for the amount so transferred which shall be collected in the manner specified for the collection of taxes on the unsecured roll."]
  -- CA:4947@RTC4947.19391012
  | .ca4947 =>
    ["The notice shall state:",
    "(a) The grounds of cancellation;",
    "(b) That collection of the tax for the year for which cancellation was made will be enforced unless cause is shown why such action should not be taken;",
    "(c) That the assessee may demand a hearing by the board of supervisors within ten days after the notice is sent.",
    "If demanded, the board of supervisors shall set a time for the hearing and its decision is final as to whether or not collection of the tax should be enforced. If any portion of the property was taxable for the year for which cancellation is made, the board of supervisors shall order collection of the corrected tax for the year for which cancellation was made."]
  -- CA:4948@RTC4948.1943409
  | .ca4948 =>
    ["If the board of supervisors orders that collection of the tax should be enforced, the assessor shall assess the property at its value on the lien date of the year for which cancellation was made.",
    "The property shall be entered on the roll prepared or being prepared in the assessment year when the cancellation is made. The entry shall be followed with “Taxes canceled for year 19_ and collection ordered enforced by Board of Supervisors ____ 19_.”",
    "The amount charged against the property on the roll on which it is entered shall be the corrected tax for the year for which the cancellation was made. No penalties or other charges shall be charged on this assessment except those which may attach to other property assessed for the year in which this property is placed on the roll. If the tax rate for the year for which the cancellation is made has not been held invalid by a court, the tax rate to be applied shall be the rate fixed for such year. If the tax rate or any portion of it has been held invalid by a final judgment of a court, the corrected tax shall be determined by the auditor by applying all such judgments in the manner prescribed by the Controller.",
    "Any revenue received on this assessment for the year for which cancellation is made shall be treated like revenue received from delinquent taxes for such year.",
    "The collection of the tax shall be enforced in the same manner as the tax on other property on the roll on which it is entered."]
  -- CA:4985.05@RTC4985.05.20245661
  | .ca4985x05 =>
    ["(a) Notwithstanding any other law, but except as provided in subdivision (b), a property owner shall not be liable for interest or penalties, nor shall the tax collector take or continue any collection action, with respect to any ad valorem property taxes levied upon a property if the property owner satisfies all of the following requirements annually while receiving the benefit:",
    "(1) The property owner supplies evidence to the tax collector that the property owner has submitted to the county assessor an application for an exemption pursuant to subdivision (g) of Section 214, including, but not limited to, the information required under Section 254.",
    "(2) The property owner supplies evidence to the tax collector that they received a reservation of tax credits from the California Tax Credit Allocation Committee or an award of funds from the Department of Housing and Community Development, including a copy of the reservation letter or notice of award.",
    "(3) Facilities are in the course of construction, as defined in Section 214.2 of the Revenue and Taxation Code.",
    "(b) The treatment of delinquent installments of ad valorem property tax and associated penalties and interest under subdivision (a) shall not apply to any of the following:",
    "(1) The prorated portion of any delinquent installments of ad valorem property taxes that are related to improvements not eligible for an exemption or to residential units not restricted as affordable to lower and very low income households pursuant to the reservation of tax credits from the California Tax Credit Allocation Committee or the award of funds from the Department of Housing and Community Development.",
    "(2) Any late or delinquent installments of ad valorem property taxes related to property which the assessor, upon completion of its review of the application for exemption pursuant to subdivision (g) of Section 214, has deemed ineligible for exemption.",
    "(3) Any delinquent installment of ad valorem taxes for property that, after four years from the date the claim for the welfare exemption was filed with the assessor, has not been developed in a manner that would make the property eligible for exemption under subdivision (g) of Section 214.",
    "(c) An eligible property owner who is not liable for penalties or interest under this section shall provide verification of eligibility to the tax collector annually. The tax collector shall provide the list of eligible properties to the assessor.",
    "(d) If an assessor deems an application ineligible for exemption, as described in paragraph (2) of subdivision (b), they shall make the notice required in paragraph (2) of subdivision (c) of Section 254.5 and provide a copy of the notification to the tax collector upon receipt of the annual eligibility list.",
    "(e) Any bill, notice of deficiency, or other routine communication sent to the taxpayer from the tax collector shall not constitute a collection action under this section.",
    "(f) This section shall apply to property tax installments that are due and payable from December 10, 2025, to April 10, 2031."]
  -- CA:4985.1@RTC4985.1.1972776
  | .ca4985x1 =>
    ["In charter counties with a population of over 1,300,000, all or a portion of the duties imposed upon the auditor pursuant to Section 4985 may, upon approval of the auditor and by resolution of the board of supervisors, be transferred to the tax collector.",
    "The tax collector shall make a report to the auditor in the manner prescribed by the auditor of any cancellation made pursuant to this section."]
  -- CA:4985@RTC4985.199994131
  | .ca4985 =>
    ["Any delinquent penalty, cost, redemption penalty, interest, or redemption fee, heretofore or hereafter attached, shall upon satisfactory proof submitted by the tax collector, the auditor, or the assessor, be canceled by the auditor upon a showing that the delinquent penalty, cost, redemption penalty, interest, or redemption fee has attached because of either of the following:",
    "(a) An error of the tax collector, the auditor, or the assessor.",
    "(b)They were unable to complete valid procedures initiated prior to the delinquency date. The collection shall be made upon the further showing that payment of the corrected or additional amount was made within 30 days from the date that the correction was entered on the roll or abstract record."]
  -- CA:4985.2@RTC4985.2.20251744
  | .ca4985x2 =>
    ["Any penalty, costs, or other charges resulting from tax delinquency may be canceled by the auditor or the tax collector upon a finding of any of the following:",
    "(a) Failure to make a timely payment is due to reasonable cause and circumstances beyond the taxpayer’s control, and occurred notwithstanding the exercise of ordinary care in the absence of willful neglect, provided the principal payment for the proper amount of the tax due is made no later than June 30 of the fourth fiscal year following the fiscal year in which the tax became delinquent.",
    "(b) There was an inadvertent error in the amount of payment made by the taxpayer, provided the principal payment for the proper amount of the tax due is made within 10 days after the notice of shortage is mailed by the tax collector.",
    "(c) The cancellation was ordered by a local, state, or federal court.",
    "(d) (1) Failure to make a timely payment is due to a documented hardship, as determined by the tax collector, arising from a shelter-in-place order if the principal payment for the proper amount of tax due is paid no later than June 30 of the fiscal year in which the payment first became delinquent.",
    "(2) For purposes of this subdivision, “shelter-in-place order” means an order that meets all of the following criteria:",
    "(A) The order is issued by the Governor or the local health officer of the city, county, or city and county in which the property is located or in which the property owner resides.",
    "(B) The order is enforceable under Section 101029 or 120295 of the Health and Safety Code.",
    "(C) The order requires all persons to remain in their place of residence, except for essential activities as defined in the order.",
    "(e) (1) Failure to make a timely payment is due to a documented hardship, as determined by the tax collector, arising from the Chiquita Canyon elevated temperature landfill event, if the principal payment for the proper amount of tax due is paid no later than June 30 of the fourth fiscal year following the fiscal year in which the tax became delinquent.",
    "(2) For purposes of this subdivision, “Chiquita Canyon elevated temperature landfill event” means an event that meets all of the following criteria:",
    "(A) The elevated temperature landfill event occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles and began in 2022.",
    "(B) The Department of Toxic Substances Control issued an imminent and substantial endangerment order to the owners of the landfill."]
  -- CA:4986@RTC4986.200440712
  | .ca4986 =>
    ["(a) All or any portion of any tax, penalty, or costs, heretofore or hereafter levied, shall, on satisfactory proof, be canceled by the auditor if it was levied or charged:",
    "(1) More than once.",
    "(2) Erroneously or illegally.",
    "(3) On the canceled portion of an assessment that has been decreased pursuant to a correction authorized by Article 2 (commencing with Section 4876) of Chapter 2.",
    "(4) On property that did not exist on the lien date.",
    "(5) On property annexed after the lien date by the public entity owning it.",
    "(6) On property acquired by the United States, the state, or by any county, city, school district or other public entity, to the extent provided in Article 5 (commencing with Section 5081).",
    "(7) On that portion of an assessment in excess of the value of the property as determined by the assessor pursuant to Section 469.",
    "(b) No cancellation under paragraph (2) of subdivision (a) may be made in respect of all or any portion of any tax, or penalties or costs attached thereto, collectible by county officers on behalf of a city without the written consent of the city attorney or other officer designated by the city council unless the city council has authorized the cancellation by county officers. The resolution shall remain effective until rescinded by the city council.",
    "(c) If the tax, penalty, or costs, are collected more than four years following the enrollment of the tax bill, the cancellation authorized pursuant to subdivision (a) may be performed if the cancellation action is initiated within 120 days of the payment."]
  -- CA:4986.8@RTC4986.8.199552714
  | .ca4986x8 =>
    ["(a) On recommendation of the tax collector, the auditor may cancel any tax bill if the amount is so small as not to justify the cost of collection.",
    "(b) Any penalties, costs, fees, or special assessments, excluding improvement bonds, that are the result of nonpayment of any tax bill which is canceled pursuant to this section may also be canceled."]
  -- CA:5011@RTC5011.1957155
  | .ca5011 =>
    ["All or any portion of any assessment of state-assessed property heretofore or hereafter levied may, on satisfactory proof, be canceled by the board if it was made:",
    "(a) More than once.",
    "(b) Erroneously or illegally.",
    "(c) On improvements when the improvements did not exist on the lien date."]
  -- CA:4986.5@RTC4986.5.19592013
  | .ca4986x5 =>
    ["When real property is distributed by description to the State after the lien date because there are no known heirs or because the estate or any portion thereof is to be distributed to heirs, devisees, or legatees whose whereabouts are unknown, taxes upon such real property shall not be paid for a period of five years after the date of entry of the decree of distribution except as provided in this section.",
    "(a) If five years after the date of entry of the decree of distribution elapse without claim by the heirs of decedent or other persons entitled to make such claim, all taxes shall be canceled by the auditor on order of the board of supervisors with the written consent of the district attorney.",
    "(b) If during the five-year period the real property is claimed by the heirs of decedent or other persons entitled to make such claim, all taxes upon such real property become due upon the approval of the claim, and shall be collected in the manner provided by law.",
    "(c) If during the five-year period the State sells the real property it shall credit the proceeds of the sale to the particular estate and all taxes thereon shall be canceled. If the proceeds are claimed within the five-year period and the claim is allowed, the Controller shall deduct from the amount allowed to be paid to the claimant and remit to the taxing agency an amount equal to all taxes canceled plus any other amounts which would have been necessary to redeem the property at the time of cancellation, in accordance with an estimate thereof by the redemption officer."]
  -- CA:4986.6@RTC4986.6.200488810
  | .ca4986x6 =>
    ["(a) When any real property escheats to the state after the lien date and is not distributed by description, either because it is unknown, or is included in a general distribution clause without description, or is property as to which no probate proceedings have been taken, all taxes levied upon the real property are valid and any tax sale for those taxes conveys the same title thereto as if no escheat had occurred, notwithstanding any provision of law to the contrary. All those taxes levied upon the real property and tax sales duly taken pursuant to law occurring before the effective date of this section are hereby validated.",
    "(b) If real property as described in subdivision (a) is discovered prior to tax sale by delivery to the tax collector of a certified death certificate, the public administrator of the county where the decedent resided at the time of death, and in the county in which the property is situated, if different, shall be notified of the decedent’s property that is subject to loss, injury, waste or misappropriation under Section 7600 of the Probate Code. The public administrator of the county where the decedent resided at the time of death shall take possession or control of the property under Section 7601 of Probate Code and conduct a probate investigation as authorized under Sections 7602 and 7603 of the Probate Code. Following the probate investigation, the public administrator shall do one of the following:",
    "(1) If a person with a higher priority cannot be found to assume responsibility for the estate, the public administrator of the county where the decedent resided at the time of death shall immediately commence probate proceedings with respect to the property, and the tax sale may not be made. The probate proceedings may be summary proceedings, as authorized by Section 7660 of the Probate Code, or formal proceedings as authorized by Letters of Administration from the Superior Court under Section 7620 of the Probate Code. A tax sale may not be made until the probate process is completed.",
    "(2) If a person with a higher priority cannot be found to assume responsibility for the estate, and the value of the estate will not cover the taxes, the secured liens, and the cost of probate, the public administrator of the county where the decedent resided at the time of death, as authorized by Section 7603 of Probate Code, shall notify the tax collector in writing that the public administrator has investigated the estate and has determined that the anticipated equity in the property after settlement of all secured liens and taxes does not warrant opening estate administration, at which time the tax sale may proceed."]
  -- CA:4991@RTC4991.198531689
  | .ca4991 =>
    ["If the tax collector declares property to be tax defaulted for taxes which were a lien on the property for any year, and:",
    "(a) The taxes for that year had been paid prior to that date, or",
    "(b) The taxes have been legally canceled, or",
    "(c) The taxes are valid but an error subsequent to the levy of the taxes renders void the declaration; the tax collector, with the approval of the auditor, shall cancel the declaration. The fact and date of the cancellation shall be entered on the abstract or electronic data processing records.",
    "If the tax collector is not operating under the provisions of Article 2 (commencing with Section 3446) of Chapter 2 of Part 6, the tax collector shall transmit a copy of the cancellation to the Controller in the form prescribed by the Controller."]
  -- CA:4992@RTC4992.199849727
  | .ca4992 =>
    ["If the tax collector declares property subject to a power of sale pursuant to Section 3691 and, either (a) the declaration that the property is tax defaulted is canceled under Section 4991, or (b) the power to sell is void because of any error occurring subsequent to the declaration, then the tax collector, with the approval of the auditor, shall cancel the power to sell in the form prescribed by the Controller. The cancellation shall be acknowledged, without charge, and shall be recorded with the county recorder, without charge.",
    "The fact and date of the cancellation shall be entered on the abstract or electronic data processing records."]
  -- CA:5029@RTC5029.1939154
  | .ca5029 =>
    ["This article does not apply to:",
    "(a) Lands acquired by the State on a sale for taxes, when the deed is required to be filed with the Controller.",
    "(b) Swamp and overflowed lands."]
  -- CA:5061@RTC5061.1939154
  | .ca5061 =>
    ["As used in this article, “public land” means:",
    "(a) The possession of, claim to, or right to the possession of land belonging to the United States.",
    "(b) Land on which final payment had not been made to the United States at the time of assessment.",
    "(c) Land sold by this State on which the full purchase price has not been paid."]
  -- CA:5062@RTC5062.1939154
  | .ca5062 =>
    ["If any public land is heretofore or hereafter assessed and the taxes are not paid, the board of supervisors shall order the auditor to cancel the assessment if:",
    "(a) Verified application is made by the owner of the land, and",
    "(b) The applicant files with the board of supervisors a certificate of the Register of the United States Lands Office, or of the State Lands Commission, showing that the assessee or his successor in interest never received a patent or otherwise acquired title to the land."]
  -- CA:5063@RTC5063.1939154
  | .ca5063 =>
    ["This article does not apply if the assessee of the public land, after the assessment:",
    "(a) Obtained from the United States or this State a patent or the absolute title to the land.",
    "(b) Retains any interest in the land.",
    "(c) Has been in possession of the land."]
  -- CA:5081@RTC5081.197931
  | .ca5081 =>
    ["As used in this article, “exempt property” means:",
    "(a) Property acquired by the United States that becomes exempt from taxation under the laws of the United States.",
    "(b) Property acquired by the state or by a county, city, school district, or other public entity, that becomes exempt from taxation under the laws of the state."]
  -- CA:5082.1@RTC5082.1.19856502
  | .ca5082x1 =>
    ["Every public entity shall do all of the following:",
    "(a) Provide the local assessor and auditor a copy of the instrument evidencing the acquisition of property by the entity.",
    "(b) Indicate on the instrument referred to in subdivision (a) the date of apportionment.",
    "(c) Request the auditor to cancel taxes for the remaining portion of the fiscal year after the date of apportionment.",
    "(d) Provide a map of the acquired property."]
  -- CA:5082@RTC5082.197931
  | .ca5082 =>
    ["For purposes of this article, the “date of apportionment” is the earliest of the following times:",
    "(a) The date the conveyance to the acquiring entity or the final order of condemnation is recorded.",
    "(b) The date of actual possession by the acquiring entity.",
    "(c) The date upon or after which the acquiring entity may take possession as authorized by an order for possession or by a declaration of taking."]
  -- CA:5084@RTC5084.197931
  | .ca5084 =>
    ["(a) No cancellation shall be made of all or any portion of any unpaid taxes or any penalties or costs levied for prior tax years that constitute a lien at the time of acquisition of exempt property.",
    "(b) Such unpaid taxes, penalties, and costs shall be paid through escrow at the close of escrow or from the award in eminent domain, or if unpaid for any reason, shall be transferred to the unsecured roll pursuant to Section 5090 and are collectible from either the person from whom the property was acquired or the public entity that acquired the property."]
  -- CA:5086@RTC5086.198883027
  | .ca5086 =>
    ["If exempt property is acquired by negotiated purchase, gift, devise, or eminent domain after commencement of the fiscal year for which the current taxes are a lien on the property:",
    "(a) The portion of the current taxes and any penalties and costs that are allocable to the part of the fiscal year that ends on the day before the date of apportionment shall be paid through escrow at the close of escrow or from the award in eminent domain.",
    "(b) The portion of the current taxes and any penalties and costs that are allocable to the part of the fiscal year that begins on the date of apportionment shall be canceled and are not collectible either from the person from whom the property was acquired or from the public entity that acquired the property.",
    "(c) If the amount of taxes or special assessment liens is unknown, the portion of the current taxes attributable to the period of the fiscal year that ends on the day before the date of apportionment shall be ascertained by the auditor on a pro rata basis of the previous year’s taxes, and shall be paid to the tax collector. The auditor shall adjust the assessment roll and the tax charge accordingly."]
  -- CA:5086.2@RTC5086.2.20249221
  | .ca5086x2 =>
    ["If the cancellation of taxes under this article will result in a refund, the auditor shall either process the refund to the payer of the tax or notify the payer in writing of the requirements for obtaining a refund pursuant to Section 5097. The notice shall state that the payer of the tax is entitled to a refund and that a claim for a refund shall be filed, pursuant to Section 5097, within 60 days of the date of the notice.",
    "Notwithstanding Section 5097, a claim for a refund shall be deemed timely filed if it is filed within 60 days of the date of the notice."]
  -- CA:5090@RTC5090.198531692
  | .ca5090 =>
    ["(a) If taxes, penalties, and costs that are not subject to cancellation pursuant to this article are unpaid at the time set for the declaration of default of property on the secured roll, they shall be transferred to the unsecured roll pursuant to Section 2921.5, and collected as provided therein.",
    "(b) The statute of limitations on any suit brought to collect taxes, penalties, and costs transferred to the unsecured roll commences to run on the date of transfer, which date shall be entered on the unsecured roll by the auditor opposite the name of the assessee at the time the transfer is made.",
    "(c) The amount of taxes, penalties, and costs collectible on the unsecured roll from a public entity pursuant to this article shall not exceed the amount paid for the property or awarded in the proceeding.",
    "(d) The person from whom the property was acquired is liable to the public entity that acquired the property for any taxes, penalties, and costs collected on the unsecured roll from the public entity."]
  -- CA:5091@RTC5091.20163002
  | .ca5091 =>
    ["(a) If a public entity proposes to acquire property for a public use that will make the property exempt from taxation, the public entity shall give notice to the county assessor, the county tax collector, and to any public entities whose taxes are not collected by the county tax collector but who at the time exercise the right of assessment and taxation.",
    "(b) The notice shall be given within a reasonable time following the initial budgeting of funds for the proposed acquisition, and shall state all of the following:",
    "(1) The approximate extent of the proposed project.",
    "(2) The estimated time of completion of all acquisitions necessary for the proposed project.",
    "(c) This section creates no rights or liabilities and does not affect the validity of any property acquisitions by negotiated purchase or eminent domain."]
  -- CA:5096.7@RTC5096.7.197931
  | .ca5096x7 =>
    ["If taxes have been paid on property acquired by negotiated purchase by any public entity designated in Section 5081 after the commencement of the fiscal year for which the taxes are a lien on the property, the portion of such taxes which are allocable to that part of the fiscal year which begins on the date of apportionment determined pursuant to Section 5082 and made uncollectible if unpaid by virtue of Section 5086, shall be deemed erroneously collected and shall be refunded to the person who has paid the tax, where the person was not otherwise reimbursed for that portion of the taxes by the public entity which acquired the property.",
    "Refunds under this section shall be applicable to taxes paid on either the secured or unsecured rolls."]
  -- CA:5096.1@RTC5096.1.1976164
  | .ca5096x1 =>
    ["Except as hereinafter provided, taxes collected on behalf of a local agency from a taxpayer whose property has been annexed to a second local agency but was not detached from the first local agency due to error or inadvertence shall be deemed to have been erroneously collected for purposes of Section 5096 if the governing board of the first local agency makes a finding by resolution that detachment proceedings were not commenced due to excusable neglect. If the first local agency is a fire protection district the governing body of the annexing agency may make the finding by resolution that detachment proceedings were not commenced following annexation due to excusable neglect. For purposes of determining the amount of the refund the property shall be deemed to have been detached from the first local agency on the date annexation proceedings were completed.",
    "This section shall not apply to taxes which would be collectible under authority of Government Code Section 56492 even though the annexed property had been detached from the special district."]
  -- CA:5096@RTC5096.201135210
  | .ca5096 =>
    ["Any taxes paid before or after delinquency shall be refunded if they were:",
    "(a) Paid more than once.",
    "(b) Erroneously or illegally collected.",
    "(c) Illegally assessed or levied.",
    "(d) Paid on an assessment in excess of the ratio of assessed value to the full value of the property as provided in Section 401 by reason of the assessor’s clerical error or excessive or improper assessments attributable to erroneous property information supplied by the assessee.",
    "(e) Paid on an assessment of improvements when the improvements did not exist on the lien date.",
    "(f) Paid on an assessment in excess of the value of the property as determined pursuant to Section 1614 by the county assessment appeals board.",
    "(g) Paid on an assessment in excess of the value of the property as determined by the assessor pursuant to Section 469."]
  -- CA:5097.02@RTC5097.02.1976499
  | .ca5097x02 =>
    ["The claim shall be in writing, specifying:",
    "(a) Whether the whole assessment is claimed to be void or, if only a part, what portion.",
    "(b) The grounds on which the claim is founded."]
  -- CA:5097.2@RTC5097.2.20192586
  | .ca5097x2 =>
    ["Notwithstanding Sections 5096 and 5097, any taxes paid before or after delinquency may be refunded by the county tax collector or the county auditor, within four years after the date of payment, if:",
    "(a) Paid more than once.",
    "(b) The amount paid exceeds the amount due on the property as shown on the roll by an amount greater than twenty dollars ($20).",
    "(c) The amount paid exceeds the amount due on the property as the result of corrections to the roll or cancellations after those taxes were paid.",
    "(d) In any other case, where a claim for refund is made under penalty of perjury and is for an amount less than twenty dollars ($20).",
    "(e) The amount paid exceeds the amount due on the property as the result of a reduction attributable to a hearing before an assessment appeals board or an assessment hearing officer."]
  -- CA:5097@RTC5097.20249222
  | .ca5097 =>
    ["(a) An order for a refund under this article shall not be made, except on a claim:",
    "(1) Verified by the person who paid the tax, their guardian, executor, trustee, or administrator.",
    "(2) Except as provided in paragraph (3) or (4), filed within four years after making the payment sought to be refunded, within one year after the mailing of notice as prescribed in Section 2635, within the period agreed to as provided in Section 532.1, or within 60 days of the date of the notice prescribed by subdivision (a) of Section 4836, whichever is later.",
    "(3) (A) Filed within one year, if an application for a reduction in an assessment or an application for equalization of an assessment has been filed pursuant to Section 1603 and the applicant does not state in the application that the application is intended to constitute a claim for a refund, of either of the following events, whichever occurs first:",
    "(i) After the county assessment appeals board makes a final determination on the application for reduction in assessment or on the application for equalization of an escape assessment of the property, and mails a written notice of its determination to the applicant and the notice does not advise the applicant to file a claim for refund.",
    "(ii) After the expiration of the time period specified in subdivision (c) of Section 1604 if the county assessment appeals board fails to hear evidence and fails to make a final determination on the application for reduction in assessment or on the application for equalization of an escape assessment of the property.",
    "(B) Filed within six months, if an application for a reduction in an assessment or an application for equalization of an assessment has been filed pursuant to Section 1603 and the applicant does not state in the application that the application is intended to constitute a claim for a refund, after the county assessment appeals board makes a final determination on the application for reduction in assessment or on the application for equalization of an escape assessment, and mails a written notice of its determination to the applicant and the notice advises the applicant to file a claim for refund within six months of the date of the county assessment appeals board’s final determination.",
    "(4) Filed within eight years after making the payment sought to be refunded, or within 60 days of the notice prescribed by subdivision (a) of Section 4836, whichever is later, if the claim for refund is filed on or after January 1, 2015, and relates to the disabled veterans’ exemption described in Section 205.5.",
    "(b) An application for a reduction in an assessment filed pursuant to Section 1603 shall also constitute a sufficient claim for refund under this section if the applicant states in the application that the application is intended to constitute a claim for refund. If the applicant does not so state, the applicant may thereafter and within the period provided in paragraph (3) of subdivision (a) file a separate claim for refund of taxes extended on the assessment which the applicant applied to have reduced pursuant to Section 1603 or 1604.",
    "(c) If an application for equalization of an escape assessment is filed pursuant to Section 1603, a claim may be filed on any taxes resulting from the escape assessment or the original assessment to which the escape relates within the period provided in paragraph (3) of subdivision (a).",
    "(d) Notwithstanding subdivision (a), an order for a refund under this article may be made without a claim pursuant to Section 5105, 5108, or 5109.",
    "(e) The amendments made to this section by Chapter 656 of the Statutes of 2014 apply to claims for refund filed on or after January 1, 2015."]
  -- CA:5104@RTC5104.20249223
  | .ca5104 =>
    ["Any refund of taxes or assessments authorized pursuant to this article as a result of a reduction in the value of taxable property or as the result of corrections to the roll or cancellations after taxes or assessments were paid, may be paid to the latest recorded owner of that property as shown on the tax roll, rather than to the individual or entity who paid the amount of tax or assessment to be refunded, if both of the following conditions are met:",
    "(a) There has been no transfer of the property during or since the fiscal year for which the taxes subject to refund were levied.",
    "(b) The amount of the refund is less than ten thousand dollars ($10,000)."]
  -- CA:5105@RTC5105.20249224
  | .ca5105 =>
    ["(a) Notwithstanding Section 5097, an order for refund of taxes or assessments authorized pursuant to this article may be paid to the assessee of that property, or to the latest recorded owner of that property, as shown on the tax roll, without a claim for refund filed, if both of the following conditions are met:",
    "(1) There has been no transfer of the property during or since the fiscal year for which the taxes subject to refund were levied.",
    "(2) The amount of the refund is less than ten thousand dollars ($10,000).",
    "(b) This section shall become operative in a county only if the board of supervisors of the county adopts a resolution or ordinance approving the operation of this section."]
  -- CA:5109@RTC5109.20249226
  | .ca5109 =>
    ["Notwithstanding Section 5097, an order for refund of taxes or assessments authorized pursuant to this article may be paid to an assessee of that property, without a claim for refund filed, if the following conditions are met:",
    "(a) The refund results from an exemption described in Sections 201 to 242, inclusive, with the exception of Section 205.5.",
    "(b) The refund would not exist but for the assessee or qualifying occupant of the property meeting the requirements for an exemption described in subdivision (a).",
    "(c) The amount of the refund is less than ten thousand dollars ($10,000)."]
  -- CA:5096.8@RTC5096.8.19909744
  | .ca5096x8 =>
    ["(a) In the case where a reduction in a base year value of real property results in a supplemental assessment for the value of the reduction being levied and charged to a subsequent owner of that property, that portion of any refund, due and owing to a former owner of that property, in the amount of the taxes on the reduction in base value after the former owner sold or transferred ownership of the property, shall be applied to satisfy that supplemental assessment.",
    "(b) Any person claiming a refund due to a reduction in base year value shall certify under penalty of perjury whether he or she has sold or transferred ownership of the property to any other person, and if so, the date of sale or transfer.",
    "(c) This section shall not apply in any county unless the board of supervisors adopts a resolution by majority vote to make the provisions of this section applicable in the county."]
end TaxLaw.StateProcedureDelinquentParcelBiddingLaw
