## 种子法罚款档次与处罚触发

《中华人民共和国种子法》 · cn_05_031 · 2022-03-01 修改施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.SeedLaw.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.SeedLaw.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 76.1 | 列举行为确立时货值金额不足一万元并处三千元以上三万元以下、恰达一万元起并处货值三倍以上五倍以下，两档在三万元相接；货值负数或行为未确立时区间无结果；可以吊销为裁量触发。 | `article76_established, article76_gates, article76_fine_characterization, article76_trigger_iff, article76_trigger_eq_act, article76_trigger_negated_iff, article76_trigger_undetermined_iff, article76_bands_meet` |
| 76.2 | 许可证被吊销时相关人员五年任职禁止触发成立；未定保留未定。 | `article76Paragraph2_established, article76Paragraph2_gates, article76Paragraph2_established_iff, article76Paragraph2_negated_iff, article76Paragraph2_undetermined_iff` |
| 77.1 | 列举行为确立时并处二万元以上二十万元以下罚款；未确立时区间无结果。 | `article77Paragraph1_established, article77Paragraph1_gates, article77Paragraph1_fine_characterization, article77Paragraph1_fine_bounds` |
| 77.2 | 未审定未登记品种发布广告与性状描述不一致逐项独立，任一确立时转致广告法触发成立。 | `article77Paragraph2_established, article77Paragraph2_gates, article77Paragraph2_established_iff, article77Paragraph2_negated_iff, article77Paragraph2_undetermined_iff` |
| 78 | 罚款两档与第76条相同且有恒等定理；情节严重未定不污染罚款区间；行为确立时任意货值下吊销触发恒等于情节严重三态（阈值两侧 999999 分与 1000000 分只换金额、严重未定时吊销同为未定），否定与未定充要齐备。 | `article78_established, article78_gates, article78_fine_characterization, article78_trigger_iff, article78_trigger_eq_serious_of_established, article78_trigger_negated_iff, article78_trigger_undetermined_iff, article78_trigger_threshold_contrast, article78_same_bands_as_article76` |
| 79 | 列举行为确立时处二千元以上二万元以下罚款。 | `article79_established, article79_gates, article79_fine_characterization, article79_fine_bounds` |
| 80 | 侵占破坏种质资源与私自采集采伐逐项独立，任一确立时并处五千元以上五万元以下罚款；造成损失另行触发赔偿。 | `article80_established, article80_gates, article80_fine_characterization, article80_compensationTrigger_iff, article80_compensationTrigger_negated_iff, article80_compensationTrigger_undetermined_iff` |
| 81.1 | 向境外提供、从境外引进、合作研究逐项独立，任一确立时并处二万元以上二十万元以下罚款。 | `article81Paragraph1_established, article81Paragraph1_gates, article81Paragraph1_fine_characterization, article81Paragraph1_fine_bounds` |
| 81.2 | 未取得批准文件与携带运输出境合取时扣留移送触发成立；任一被否定时不成立。 | `article81Paragraph2_established, article81Paragraph2_gates, article81Paragraph2_established_iff, article81Paragraph2_negated_iff, article81Paragraph2_undetermined_iff` |
| 83 | 种子企业造假时处一百万元以上五百万元以下罚款且不得再申请品种审定；造成损失另行触发赔偿。 | `article83_established, article83_gates, article83_fine_characterization, article83_barTrigger_iff, article83_compensationTrigger_iff, article83_barTrigger_negated_iff, article83_barTrigger_undetermined_iff, article83_compensationTrigger_negated_iff, article83_compensationTrigger_undetermined_iff` |
| 84 | 未按计划使用林木良种且逾期未改正时处三千元以上三万元以下罚款；未逾期时区间无结果不编码为零。 | `article84_established, article84_gates, article84_fine_characterization, article84_fine_bounds` |
| 85 | 在种子生产基地进行检疫性有害生物接种试验时处五千元以上五万元以下罚款。 | `article85_established, article85_gates, article85_fine_characterization, article85_fine_bounds` |
| 86 | 拒绝阻挠监督检查时处二千元以上五万元以下罚款且停产停业整顿裁量触发成立；构成违反治安管理行为另行转致治安管理处罚；拒阻未核且治安行为确立时转致保留未定，停产停业与转致的否定、未定充要齐备。 | `article86_established, article86_gates, article86_fine_characterization, article86_suspensionTrigger_iff, article86_referralTrigger_iff, article86_suspensionTrigger_eq_obstruct, article86_suspensionTrigger_negated_iff, article86_suspensionTrigger_undetermined_iff, article86_referralTrigger_negated_iff, article86_referralTrigger_undetermined_iff, article86_referralTrigger_obstruct_undetermined` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S031），全法共92条。既有登记第71、72、74、75、82条不重证；第73条权属争议诉讼、第87、88条赔偿、第89条刑事责任不在本专题内。第76条第1款、第77条第1款、第78条第1款、第79条冒号后列举项镜像未逐项给出原文，列举行为以单一外部事实入参。罚款与货值金额以整数分计、档次含本数，货值负数区间无结果。责令改正、责令停止违法行为、没收违法所得和种子不在结论内；吊销、任职禁止、赔偿、转致、停产停业整顿只核触发，「可以」类为裁量触发。待法学复核：列举项原文补齐与逐项拆分、货值金额核定口径、情节严重口径、五年任职禁止起算。
