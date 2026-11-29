/-
D63 Item 6 (W16R2 Shieldstral `export_u1`), Wave 1B: **stage IN-C & OUT-C W16R2 boundary-coupled algebraic soundness
adapter** (re-exporting the modular OUT-C and IN-C halves).

* `ZK60Formal.RunStgShieldU1OutAlg`: `bxUxVW16`, `vwLoc_bxUxVW16`, `outc_identIn_w16`, `outc_io0_val_w16`,
  `outc_io0_eq_w16`, `shdOutcDataW16`, `shd_outC_of_parts_w16`, `shd_outc_sat_rd_w16`, `shd_outc_doomAt_w16`.
* `ZK60Formal.RunStgShieldU1InAlg`: `shdIncDataW16`, `shd_ΛIW16`, `shd_hLuStg_w16`, `shdIncDataW16_X`,
  `shdIncDataKW16`, `shdIncDataKW16_X`, `shdIncLayW16`, `shdIncLayW16_bosTmpl`, `shd_inSat_of_goodK_w16`,
  `shdQzcR_vals_w16`, `shdTzcR_vals_w16`, `shd_hLI_of_slots_w16`, `vwLoc_shdIncDataKW16`, `shdIncDataKW16_head`,
  `shd_inc_qt_w16`, `shd_hLI_of_sum_w16`, `shd_inc_qt_run_w16`, `shd_hLI_run_w16`, `shd_hLI_of_rd_w16`,
  `shd_hLI_runR_w16`, `shd_bosTmpl_of_rd_w16`, `vwLoc_shdIncDataW16`, `shdIncDataW16_head`,
  `shdIncDataKW16_tok_head`, `shd_inSat_join_w16`, `shd_inGood_of_lu_w16`, `shd_bt_rd_w16`, `shd_tok_rd_w16`,
  `shd_inSat_rd_w16`, `shd_hdinX_gen_w16` (plus the `K`-projection/base-field bridge helpers).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgShieldU1OutAlg
import ZK60Formal.RunStgShieldU1InAlg
