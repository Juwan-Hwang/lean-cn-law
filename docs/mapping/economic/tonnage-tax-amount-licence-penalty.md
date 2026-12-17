## 船舶吨税应纳税额、执照填发与继续有效、执照副本与罚款幅度

《中华人民共和国船舶吨税法》 · cn_05_051 · 2017-12-27 通过，2018-07-01 施行，2018-10-26 修正版为现行版本 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty` · 命名空间 `CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2、4 第1款、5、21 净吨位定义 | 税目、税率依照所附《吨税税目税率表》执行，按照净吨位和执照期限征收；净吨位以船籍国（地区）政府签发或者授权签发的吨位证明书标明者为准，应纳税额为净吨位乘以适用税率，净吨位越大税额不减，净吨位为零时税额为零；净吨位来源未确认、净吨位为负或者税率为负时不产生金额，不编码为零。附表各档具体税率数值不在本专题内，适用税率由外部核定。 | `taxPayable_of_established`, `taxPayable_unestablished_none`, `taxPayable_invalid_none`, `taxPayable_monotone_tonnage`, `taxPayable_zero_tonnage` |
| 6 第2款 | 应税船舶负责人缴纳吨税或者提供担保后，海关按照其申领的执照期限填发吨税执照；主体、缴纳与担保至少其一、填发期限与申领期限一致均成立时填发义务成立，任一前提被否定或者未定时本条不给出结论，保留未定，不推定海关不得填发。 | `licenceIssuance_established_iff`, `licenceIssuance_never_negated`, `licenceIssuance_undetermined_propagates` |
| 15 | 执照期限内因税目税率调整或者船籍改变导致适用税率变化的，执照继续有效；因船籍改变的，办理出入境手续时应当提供船籍改变的证明文件。仅因税目税率调整的，第2款不给出证明义务结论，保留未定；不触发本条不等于执照失效。 | `rateChangeContinuation_continues_iff`, `rateChangeContinuation_proof_iff`, `rateChangeContinuation_schedule_only` |
| 16 | 吨税执照在期满前毁损或者遗失的，应当向原发照海关书面申请核发吨税执照副本，不再补税；条文未限定申请主体，不另设主体门控，期满前毁损或者遗失、书面申请均成立时核发副本义务成立且补税被明确否定，前提未齐时两项均保留未定。 | `duplicateLicence_iff`, `duplicateLicence_undetermined_propagates` |
| 18 | 有列明行为之一的，罚款二千元以上三万元以下，含两端，幅度外（含两端外侧邻近分数值）为幅度外，行为被否定或者未定时保留未定；不缴或者少缴应纳税款是与列明行为并列的独立触发情形，不以列明行为成立为前提，罚款为该税款百分之五十以上五倍以下且不低于二千元，含各端。该税款为正数但低于四百元时五倍上限低于二千元下限，三项约束无共同取值；达到四百元时幅度非空，恰为四百元时幅度内罚款唯一为二千元。 | `baseFine_established_iff`, `baseFine_boundaries`, `unpaidFine_established_iff`, `unpaidFine_boundaries`, `unpaidFine_empty_below_400`, `unpaidFine_nonempty_at_least_400`, `unpaidFine_unique_at_400` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S051）。第1、3、4条第2款、8、10、12、14、17条已有既有模块登记，第9条免征已有既有证明，本专题不重证；附表各档具体税率数值、拖船与游艇折合净吨位及百分之五十计征不在本专题内。第18条不缴或者少缴税款低于四百元时三项约束无共同取值，属于有待司法解释、行政解释或实施细则填补的规范空白还是有意设计，待法学复核，未主张立法缺陷；第16条申请主体条文未明示，本模型不另设主体门控，实务申请资格待法学复核。
