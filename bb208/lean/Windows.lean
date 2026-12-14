import Window

/-! All local windows, checked by kernel reduction. The external words
    are universally quantified. -/
set_option autoImplicit false
namespace BBZ.Binary.Win
open Letter
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable (L R : Word)

theorem B_h :
    Trip (atPort B (L++[]) ([h]++R)) (atPort E (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem B_hd :
    Trip (atPort B (L++[h]) ([d]++R)) (atPort REW (L++[]) ([d,d]++R)) :=
  win 4 rfl L R

theorem B_z :
    Trip (atPort B (L++[]) ([z]++R)) (atPort B (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem B_zd :
    Trip (atPort B (L++[z]) ([d]++R)) (atPort SHL0 (L++[]) ([d,d]++R)) :=
  win 4 rfl L R

theorem B_o :
    Trip (atPort B (L++[]) ([o]++R)) (atPort B (L++[o]) ([]++R)) :=
  win 1 rfl L R

theorem CZ_C0_h :
    Trip (atPort CZ_C0 (L++[h]) ([]++R)) (atPort SHL0 (L++[]) ([h]++R)) :=
  win 1 rfl L R

theorem CZ_C0_z :
    Trip (atPort CZ_C0 (L++[z]) ([]++R)) (atPort CZ_C0 (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem CZ_C0_o :
    Trip (atPort CZ_C0 (L++[o]) ([]++R)) (atPort CZ_C0 (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem CZ_C1_h :
    Trip (atPort CZ_C1 (L++[h]) ([]++R)) (atPort SHL1 (L++[]) ([h]++R)) :=
  win 1 rfl L R

theorem CZ_C1_z :
    Trip (atPort CZ_C1 (L++[z]) ([]++R)) (atPort CZ_C1 (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem CZ_C1_o :
    Trip (atPort CZ_C1 (L++[o]) ([]++R)) (atPort CZ_C1 (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem CZ_FIND_h :
    Trip (atPort CZ_FIND (L++[]) ([h]++R)) (atPort B (L++[h]) ([]++R)) :=
  win 1 rfl L R

theorem CZ_FIND_dh :
    Trip (atPort CZ_FIND (L++[]) ([d,h]++R)) (atPort CZ_C0 (L++[]) ([z,h]++R)) :=
  win 8 rfl L R

theorem CZ_FIND_dz :
    Trip (atPort CZ_FIND (L++[]) ([d,z]++R)) (atPort CZ_C0 (L++[]) ([z,d]++R)) :=
  win 12 rfl L R

theorem CZ_FIND_do :
    Trip (atPort CZ_FIND (L++[]) ([d,o]++R)) (atPort CZ_C1 (L++[]) ([o,d]++R)) :=
  win 12 rfl L R

theorem CZ_FIND_z :
    Trip (atPort CZ_FIND (L++[]) ([z]++R)) (atPort CZ_FIND (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem CZ_FIND_o :
    Trip (atPort CZ_FIND (L++[]) ([o]++R)) (atPort CZ_FIND (L++[o]) ([]++R)) :=
  win 1 rfl L R

theorem D0_zzd :
    Finish (atPort D0 (L++[]) ([z,z,d]++R)) 0 :=
  win_halt 6 _ (by decide) rfl L R

theorem D0_zzzd :
    Finish (atPort D0 (L++[]) ([z,z,z,d]++R)) 1 :=
  win_halt 8 _ (by decide) rfl L R

theorem D0_zzo :
    Trip (atPort D0 (L++[]) ([z,z,o]++R)) (atPort D0 (L++[d,d,d]) ([]++R)) :=
  win 5 rfl L R

theorem D0_zo :
    Trip (atPort D0 (L++[]) ([z,o]++R)) (atPort D0 (L++[d,d]) ([]++R)) :=
  win 3 rfl L R

theorem D0_ozzo :
    Trip (atPort D0 (L++[]) ([o,z,z,o]++R)) (atPort E (L++[d,d,h,d]) ([]++R)) :=
  win 7 rfl L R

theorem D0_ozoz :
    Trip (atPort D0 (L++[]) ([o,z,o,z]++R)) (atPort VAR (L++[d,d,o,z]) ([]++R)) :=
  win 9 rfl L R

theorem D0_oozz :
    Trip (atPort D0 (L++[]) ([o,o,z,z]++R)) (atPort E (L++[d,d,z,d]) ([]++R)) :=
  win 15 rfl L R

theorem D0_ooozz :
    Trip (atPort D0 (L++[]) ([o,o,o,z,z]++R)) (atPort E (L++[d,d,h,z,d]) ([]++R)) :=
  win 17 rfl L R

theorem E_dd :
    Trip (atPort E (L++[d]) ([d]++R)) (atPort E (L++[o,d]) ([]++R)) :=
  win 5 rfl L R

theorem E_z :
    Trip (atPort E (L++[]) ([z]++R)) (atPort F (L++[]) ([h]++R)) :=
  win 2 rfl L R

theorem E_zd :
    Trip (atPort E (L++[z]) ([d]++R)) (atPort E (L++[z,d]) ([]++R)) :=
  win 3 rfl L R

theorem E_o :
    Trip (atPort E (L++[]) ([o]++R)) (atPort E (L++[h]) ([]++R)) :=
  win 1 rfl L R

theorem ES_h :
    Trip (atPort ES (L++[]) ([h]++R)) (atPort SHL0 (L++[]) ([o]++R)) :=
  win 2 rfl L R

theorem ES_z :
    Trip (atPort ES (L++[]) ([z]++R)) (atPort ES (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem ES_o :
    Trip (atPort ES (L++[]) ([o]++R)) (atPort ES (L++[o]) ([]++R)) :=
  win 1 rfl L R

theorem F_h :
    Trip (atPort F (L++[h]) ([]++R)) (atPort B (L++[o]) ([]++R)) :=
  win 6 rfl L R

theorem F_hd :
    Trip (atPort F (L++[h,d]) ([]++R)) (atPort KZ_WIPE (L++[z,h]) ([]++R)) :=
  win 8 rfl L R

theorem F_hzd :
    Trip (atPort F (L++[h,z,d]) ([]++R)) (atPort KY_FIND (L++[d,z,d]) ([]++R)) :=
  win 12 rfl L R

theorem F_dd :
    Trip (atPort F (L++[d,d]) ([]++R)) (atPort KY_FIND (L++[h,d]) ([]++R)) :=
  win 8 rfl L R

theorem F_dzd :
    Trip (atPort F (L++[d,z,d]) ([]++R)) (atPort ES (L++[d,d,h]) ([]++R)) :=
  win 8 rfl L R

theorem F_z :
    Trip (atPort F (L++[z]) ([]++R)) (atPort F (L++[]) ([z]++R)) :=
  win 3 rfl L R

theorem F_zzd :
    Trip (atPort F (L++[z,z,d]) ([]++R)) (atPort CZ_C0 (L++[]) ([z,z,d]++R)) :=
  win 7 rfl L R

theorem F_o :
    Trip (atPort F (L++[o]) ([]++R)) (atPort F (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem F_od :
    Trip (atPort F (L++[o,d]) ([]++R)) (atPort KY_FIND (L++[o,d]) ([]++R)) :=
  win 6 rfl L R

theorem KY_FIND_hdh :
    Trip (atPort KY_FIND (L++[h,d]) ([h]++R)) (atPort E (L++[z,h,d]) ([]++R)) :=
  win 17 rfl L R

theorem KY_FIND_z :
    Trip (atPort KY_FIND (L++[]) ([z]++R)) (atPort KY_FIND (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem KY_FIND_zh :
    Trip (atPort KY_FIND (L++[z]) ([h]++R)) (atPort SHL0 (L++[]) ([h,d]++R)) :=
  win 6 rfl L R

theorem KY_FIND_o :
    Trip (atPort KY_FIND (L++[]) ([o]++R)) (atPort KY_FIND (L++[o]) ([]++R)) :=
  win 1 rfl L R

theorem KZ_WIPE_h :
    Trip (atPort KZ_WIPE (L++[]) ([h]++R)) (atPort B (L++[h]) ([]++R)) :=
  win 1 rfl L R

theorem KZ_WIPE_z :
    Trip (atPort KZ_WIPE (L++[]) ([z]++R)) (atPort KZ_WIPE (L++[h]) ([]++R)) :=
  win 1 rfl L R

theorem KZ_WIPE_o :
    Trip (atPort KZ_WIPE (L++[]) ([o]++R)) (atPort KZ_WIPE (L++[h]) ([]++R)) :=
  win 1 rfl L R

theorem REW_h :
    Trip (atPort REW (L++[h]) ([]++R)) (atPort B (L++[h]) ([]++R)) :=
  win 2 rfl L R

theorem REW_d :
    Trip (atPort REW (L++[d]) ([]++R)) (atPort D0 (L++[d]) ([]++R)) :=
  win 2 rfl L R

theorem REW_z :
    Trip (atPort REW (L++[z]) ([]++R)) (atPort REW (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem REW_o :
    Trip (atPort REW (L++[o]) ([]++R)) (atPort REW (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem SHL0_h :
    Trip (atPort SHL0 (L++[h]) ([]++R)) (atPort REW (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem SHL0_z :
    Trip (atPort SHL0 (L++[z]) ([]++R)) (atPort SHL0 (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem SHL0_o :
    Trip (atPort SHL0 (L++[o]) ([]++R)) (atPort SHL1 (L++[]) ([z]++R)) :=
  win 1 rfl L R

theorem SHL1_h :
    Trip (atPort SHL1 (L++[h]) ([]++R)) (atPort REW (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem SHL1_hd :
    Trip (atPort SHL1 (L++[h,d]) ([]++R)) (atPort SHL_RET (L++[z,o]) ([]++R)) :=
  win 6 rfl L R

theorem SHL1_dd :
    Trip (atPort SHL1 (L++[d,d]) ([]++R)) (atPort SHL_RET (L++[d,o]) ([]++R)) :=
  win 6 rfl L R

theorem SHL1_z :
    Trip (atPort SHL1 (L++[z]) ([]++R)) (atPort SHL0 (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem SHL1_zd :
    Trip (atPort SHL1 (L++[z,d]) ([]++R)) (atPort KY_FIND (L++[d,o]) ([]++R)) :=
  win 6 rfl L R

theorem SHL1_o :
    Trip (atPort SHL1 (L++[o]) ([]++R)) (atPort SHL1 (L++[]) ([o]++R)) :=
  win 1 rfl L R

theorem SHL1_od :
    Trip (atPort SHL1 (L++[o,d]) ([]++R)) (atPort B (L++[o,o]) ([]++R)) :=
  win 6 rfl L R

theorem SHL_RET_hd :
    Trip (atPort SHL_RET (L++[]) ([h,d]++R)) (atPort E (L++[h,d]) ([]++R)) :=
  win 7 rfl L R

theorem SHL_RET_ho :
    Trip (atPort SHL_RET (L++[]) ([h,o]++R)) (atPort CZ_FIND (L++[h,o]) ([]++R)) :=
  win 5 rfl L R

theorem SHL_RET_z :
    Trip (atPort SHL_RET (L++[]) ([z]++R)) (atPort SHL_RET (L++[z]) ([]++R)) :=
  win 1 rfl L R

theorem SHL_RET_o :
    Trip (atPort SHL_RET (L++[]) ([o]++R)) (atPort SHL_RET (L++[o]) ([]++R)) :=
  win 1 rfl L R

theorem VAR_zo :
    Trip (atPort VAR (L++[]) ([z,o]++R)) (atPort E (L++[d,d]) ([]++R)) :=
  win 3 rfl L R

theorem VAR_oz :
    Trip (atPort VAR (L++[]) ([o,z]++R)) (atPort VAR (L++[o,z]) ([]++R)) :=
  win 5 rfl L R

end BBZ.Binary.Win
