## 预算法中央债务余额限额、预算周转金与预算稳定调节基金、结转资金转结余、预备费动用、周转金管理、执行中新政策安排与预算调整决定

《中华人民共和国预算法》 · cn_05_019 · 2018-12-29 修正公布 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment` · 命名空间 `CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 34.2 | 中央一般公共预算举借债务实行余额管理，余额规模不得超过全国人民代表大会批准的限额。限额按年度外部配置，条文不保证各年度恒同；批准确立、余额与限额非负且余额不超过限额时剩余限额空间为限额减余额，恰达限额时空间为零，余额为限额百分之九十九点五时空间为百分之零点五、超过限额百分之零点五时不产生结果。余额超过限额、负余额、限额未批准或者批准未定时不产生结果，不编码为零空间；余额越大剩余空间越小。 | `debtHeadroom_formula`, `debtHeadroom_at_limit_zero`, `debtHeadroom_over_limit_none`, `debtHeadroom_boundary_fraction`, `debtHeadroom_invalid_or_unapproved_none`, `debtHeadroom_years_may_differ`, `debtHeadroom_monotone_balance` |
| 41 | 预算周转金按照国务院的规定设置、用于调剂预算年度内季节性收支差额；预算稳定调节基金按照国务院的规定设置、用于弥补以后年度预算资金的不足。两种用途分别成立、互不替代：年度内季节性差额确立而以后年度不足被否定时只有周转金用途成立，反之只有稳定调节基金用途成立。设置前提未定时用途未定，设置前提被否定时用途不成立。 | `fundPurpose_working_iff`, `fundPurpose_stabilization_iff`, `fundPurpose_purposes_distinct`, `fundPurpose_undetermined` |
| 42.1 | 连续两年未用完的结转资金应当作为结余资金管理：未用完确立且连续年数达到两年时触发，恰满两年在内、一年百分之九十九在外、两年半在内。未用完未定且年数达到两年时未定，年数未达两年时不触发且不因未用完未定而改变；负年数属非法输入，结果未定。 | `carryoverToSurplus_established_iff`, `carryoverToSurplus_boundary`, `carryoverToSurplus_undetermined_and_invalid` |
| 64 | 各级预算预备费的动用方案由本级政府财政部门提出、报本级政府决定，两步均确立时程序成立，任一步被否定即不成立，一步未定且无否定步时未定，已有否定步时未定不改变否定结论。 | `reserveUseProcedure_established_iff`, `reserveUseProcedure_negated_iff`, `reserveUseProcedure_undetermined` |
| 65 | 各级预算周转金由本级政府财政部门管理、不得挪作他用：管理主体确立且未挪用时合规，挪作他用确立即不合规且不因管理主体未定而受阻，未挪用未定时合规性未定。 | `workingCapitalCustody_established_iff`, `workingCapitalCustody_diversion_negates` |
| 68 | 预算执行中增加财政收入、增加财政支出、减少财政收入三类新政策并列，任一类确立且必须作出、需要进行预算调整均确立时，应当在预算调整方案中作出安排，一类确立不因其他类未定而受阻；必须作出被否定时安排义务不成立。「一般不制定」为原则性表述，不编码为绝对禁止。 | `newPolicyArrangement_established_iff`, `newPolicyArrangement_independent_types`, `newPolicyArrangement_undetermined` |
| 70 | 未经第六十九条规定的程序，各级政府不得作出预算调整的决定；已作出决定且未经该程序时纠正触发成立，应当被责令改变或者撤销；程序已履行时不触发纠正。程序履行未定且已作出决定时纠正触发未定；经批准的预算调整方案应当严格执行，未批准时严格执行义务不成立。 | `budgetAdjustment_permitted_iff`, `budgetAdjustment_correction_iff`, `budgetAdjustment_undetermined`, `budgetAdjustment_no_correction_when_procedure_followed` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S019），全法共101条。既有登记第35、40、44、52、66、67、69、71、80条不重证，第69条仅作第70条转致前提。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时使结果未定。待法学复核：债务限额的年度批准与余额口径；连续两年未用完的起算口径；第68条「一般不制定」的例外范围；责令改变与撤销之间的选择。
