import Geppetto

open LeanSVM

private theorem target_toNat_le (target : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) :
    target.toNat ≤ 2 ^ 64 - 256 := by
  have h := UInt64.le_iff_toNat_le.mp htgt
  have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
  omega

private theorem target_add_toNat (target c : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) :
    (target + c).toNat = target.toNat + c.toNat := by
  rw [UInt64.toNat_add]
  have ht := target_toNat_le target htgt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem target_add_add_toNat (target c d : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) (hd : d.toNat ≤ 96) :
    (target + c + d).toNat = target.toNat + c.toNat + d.toNat := by
  rw [UInt64.toNat_add, target_add_toNat target c htgt hc]
  have ht := target_toNat_le target htgt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem target_add_le_max (target c : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) :
    target + c ≤ 0xFFFFFFFFFFFFFFF7 := by
  rw [UInt64.le_iff_toNat_le, target_add_toNat target c htgt hc]
  have ht := target_toNat_le target htgt
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  omega

private theorem target_add_le_add (target c d : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) (hd : d.toNat ≤ 96)
    (hcd : c.toNat ≤ d.toNat) :
    target + c ≤ target + d := by
  rw [UInt64.le_iff_toNat_le, target_add_toNat target c htgt hc,
    target_add_toNat target d htgt hd]
  omega

private theorem target_add_add_le_add (target c d e : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) (hd : d.toNat ≤ 96)
    (he : e.toNat ≤ 96) (hle : c.toNat + d.toNat ≤ e.toNat) :
    target + c + d ≤ target + e := by
  rw [UInt64.le_iff_toNat_le, target_add_add_toNat target c d htgt hc hd,
    target_add_toNat target e htgt he]
  omega

private theorem target_add_add_le_add_add (target c d e f : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (hc : c.toNat ≤ 96) (hd : d.toNat ≤ 96)
    (he : e.toNat ≤ 96) (hf : f.toNat ≤ 96)
    (hle : c.toNat + d.toNat ≤ e.toNat + f.toNat) :
    target + c + d ≤ target + e + f := by
  rw [UInt64.le_iff_toNat_le, target_add_add_toNat target c d htgt hc hd,
    target_add_add_toNat target e f htgt he hf]
  omega

private theorem rec_lamports_toNat_le (recipient : UInt64)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7) :
    (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
  have h := UInt64.le_iff_toNat_le.mp hrec
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  omega

private theorem rec_lamports_add8_lt (recipient : UInt64)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7) :
    (recipient + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64 := by
  have h := rec_lamports_toNat_le recipient hrec
  omega

private theorem rec_lamports_add8_toNat (recipient : UInt64)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7) :
    (recipient + ABI.accLamportsOffset + 8).toNat =
      (recipient + ABI.accLamportsOffset).toNat + 8 := by
  rw [UInt64.toNat_add]
  have h := rec_lamports_add8_lt recipient hrec
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8]
  exact Nat.mod_eq_of_lt h

private theorem rec_disjoint_target_lamports
    (target recipient : AccountView)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset) :
    recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accLamportsOffset ∨
      target + ABI.accLamportsOffset + 8 ≤ recipient + ABI.accLamportsOffset := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
  have hO : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
  have hP : (ABI.accDataOffset : UInt64).toNat = 88 := rfl
  rcases hdisj with h | h
  · left
    rw [UInt64.le_iff_toNat_le] at h ⊢
    rw [rec_lamports_add8_toNat recipient hrec, target_add_toNat target ABI.accOwnerOffset htgt
      (by omega)] at h
    rw [rec_lamports_add8_toNat recipient hrec, target_add_toNat target ABI.accLamportsOffset htgt
      (by omega)]
    omega
  · right
    rw [UInt64.le_iff_toNat_le] at h ⊢
    rw [target_add_add_toNat target ABI.accDataOffset 8 htgt (by omega) (by omega)] at h
    rw [target_add_add_toNat target ABI.accLamportsOffset 8 htgt (by omega) (by omega)]
    omega

private theorem rec_disjoint_target_offset
    (target recipient : AccountView) (c : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (hc40 : 40 ≤ c.toNat) (hc88 : c.toNat ≤ 88) :
    target + c + 8 ≤ recipient + ABI.accLamportsOffset ∨
      recipient + ABI.accLamportsOffset + 8 ≤ target + c := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
  have hO : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
  have hP : (ABI.accDataOffset : UInt64).toNat = 88 := rfl
  rcases hdisj with h | h
  · right
    rw [UInt64.le_iff_toNat_le] at h ⊢
    rw [rec_lamports_add8_toNat recipient hrec, target_add_toNat target ABI.accOwnerOffset htgt
      (by omega)] at h
    rw [rec_lamports_add8_toNat recipient hrec, target_add_toNat target c htgt (by omega)]
    omega
  · left
    rw [UInt64.le_iff_toNat_le] at h ⊢
    rw [target_add_add_toNat target ABI.accDataOffset 8 htgt (by omega) (by omega)] at h
    rw [target_add_add_toNat target c 8 htgt (by omega) (by omega)]
    omega

private theorem target_write_disjoint_offset
    (target : UInt64) (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (c d : UInt64)
    (hc : c.toNat ≤ 96) (hd : d.toNat ≤ 96)
    (h : c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) :
    target + c + 8 ≤ target + d ∨ target + d + 8 ≤ target + c := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases h with h | h
  · left
    exact target_add_add_le_add target c 8 d htgt hc (by omega) hd (by omega)
  · right
    exact target_add_add_le_add target d 8 c htgt hd (by omega) hc (by omega)

private theorem close_s0_target
    (target recipient : AccountView) (s : SvmState) (newRec : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset) :
    (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).readU64
      (target + ABI.accLamportsOffset)) = 0 := by
  rw [SvmState.readU64_writeU64_disjoint _ (recipient + ABI.accLamportsOffset)
      (target + ABI.accLamportsOffset) newRec
      (rec_disjoint_target_lamports target recipient htgt hrec hdisj)
      hrec (target_add_le_max target ABI.accLamportsOffset htgt (by decide))]
  exact SvmState.readU64_writeU64_same s (target + ABI.accLamportsOffset) 0

private theorem close_s0_recipient
    (target recipient : AccountView) (s : SvmState) (newRec : UInt64) :
    (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).readU64
      (recipient + ABI.accLamportsOffset)) = newRec := by
  exact SvmState.readU64_writeU64_same _ (recipient + ABI.accLamportsOffset) newRec

private theorem disc_write_target_lamports
    (target : AccountView) (s : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) :
    (s.writeU64 (target + ABI.accDataOffset) 0).readU64
        (target + ABI.accLamportsOffset) =
      s.readU64 (target + ABI.accLamportsOffset) := by
  apply SvmState.readU64_writeU64_disjoint
  · rcases target_write_disjoint_offset target htgt ABI.accLamportsOffset
        ABI.accDataOffset (by decide) (by decide) (Or.inl (by decide)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · exact target_add_le_max target ABI.accDataOffset htgt (by decide)
  · exact target_add_le_max target ABI.accLamportsOffset htgt (by decide)

private theorem disc_write_recipient
    (target recipient : AccountView) (s : SvmState) (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset) :
    (s.writeU64 (target + ABI.accDataOffset) 0).readU64
        (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) := by
  apply SvmState.readU64_writeU64_disjoint
  · rcases rec_disjoint_target_offset target recipient ABI.accDataOffset htgt hrec
        hdisj (by decide) (by decide) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact target_add_le_max target ABI.accDataOffset htgt (by decide)
  · exact hrec

private theorem read_target_after_target_write
    (target : AccountView) (s : SvmState) (c b v : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hc : c.toNat ≤ 96) (hb : b.toNat ≤ 96)
    (hdisj : c.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ c.toNat) :
    (s.writeU64 (target + c) v).readU64 (target + b) =
      s.readU64 (target + b) := by
  apply SvmState.readU64_writeU64_disjoint
  · rcases target_write_disjoint_offset target htgt c b hc hb hdisj with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact target_add_le_max target c htgt hc
  · exact target_add_le_max target b htgt hb

private theorem read_recipient_after_target_write
    (target recipient : AccountView) (s : SvmState) (c v : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (hc40 : 40 ≤ c.toNat) (hc88 : c.toNat ≤ 88) :
    (s.writeU64 (target + c) v).readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) := by
  apply SvmState.readU64_writeU64_disjoint
  · rcases rec_disjoint_target_offset target recipient c htgt hrec hdisj hc40 hc88 with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact target_add_le_max target c htgt (by omega)
  · exact hrec

private theorem mem_target_after_target_write_outside
    (target : AccountView) (s : SvmState) (c v x : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hc : c.toNat ≤ 96)
    (hx : x.toNat < (target + c).toNat) :
    (s.writeU64 (target + c) v).mem x = s.mem x := by
  apply LeanSVM.CPI.mem_writeU64_outside_nat
  · rw [target_add_toNat target c htgt hc]
    have ht := target_toNat_le target htgt
    omega
  · exact Or.inl hx

private theorem mem_target_zero_inside
    (target : AccountView) (s : SvmState) (c x : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hc : c.toNat ≤ 96)
    (hx1 : (target + c).toNat ≤ x.toNat)
    (hx2 : x.toNat < (target + c).toNat + 8) :
    (s.writeU64 (target + c) 0).mem x = 0 := by
  apply LeanSVM.CPI.mem_writeU64_zero_inside
  · rw [target_add_toNat target c htgt hc]
    have ht := target_toNat_le target htgt
    omega
  · exact hx1
  · exact hx2

private theorem close_tail_spec
    (target recipient : AccountView) (s sD s' : SvmState) (newRec : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (hDt : sD.readU64 (target + ABI.accLamportsOffset) = 0)
    (hDr : sD.readU64 (recipient + ABI.accLamportsOffset) = newRec)
    (hnewRec : newRec = s.readU64 (recipient + ABI.accLamportsOffset) +
      s.readU64 (target + ABI.accLamportsOffset))
    (hs' : s' = ((((sD.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
        (target + ABI.accOwnerOffset) 0).writeU64 (target + 48) 0).writeU64
        (target + 56) 0).writeU64 (target + 64) 0) :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) +
        s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs']
    rw [read_target_after_target_write target _ 64 72 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 56 72 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 48 72 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 40 72 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 80 72 0 htgt (by decide) (by decide) (by decide)]
    exact hDt
  · rw [hs']
    rw [read_recipient_after_target_write target recipient _ 64 0 htgt hrec hdisj (by decide) (by decide)]
    rw [read_recipient_after_target_write target recipient _ 56 0 htgt hrec hdisj (by decide) (by decide)]
    rw [read_recipient_after_target_write target recipient _ 48 0 htgt hrec hdisj (by decide) (by decide)]
    rw [read_recipient_after_target_write target recipient _ 40 0 htgt hrec hdisj (by decide) (by decide)]
    rw [read_recipient_after_target_write target recipient _ 80 0 htgt hrec hdisj (by decide) (by decide)]
    rw [hDr]
    exact hnewRec
  · rw [hs']
    rw [read_target_after_target_write target _ 64 80 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 56 80 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 48 80 0 htgt (by decide) (by decide) (by decide)]
    rw [read_target_after_target_write target _ 40 80 0 htgt (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same sD (target + 80) 0
  · intro k hk
    have hk32 : k.toNat < 32 := by
      have h := UInt64.lt_iff_toNat_lt.mp hk
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
    have hk96 : k.toNat ≤ 96 := by omega
    have hxNat : (target + ABI.accOwnerOffset + k).toNat =
        target.toNat + 40 + k.toNat := by
      have h := target_add_add_toNat target ABI.accOwnerOffset k htgt (by decide) hk96
      have hO : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
      simpa [hO] using h
    have h40 : (target + 40 : UInt64).toNat = target.toNat + 40 := by
      simpa using target_add_toNat target (40 : UInt64) htgt (by decide)
    have h48 : (target + 48 : UInt64).toNat = target.toNat + 48 := by
      simpa using target_add_toNat target (48 : UInt64) htgt (by decide)
    have h56 : (target + 56 : UInt64).toNat = target.toNat + 56 := by
      simpa using target_add_toNat target (56 : UInt64) htgt (by decide)
    have h64 : (target + 64 : UInt64).toNat = target.toNat + 64 := by
      simpa using target_add_toNat target (64 : UInt64) htgt (by decide)
    rw [hs']
    have hsplit : k.toNat < 8 ∨ (8 ≤ k.toNat ∧ k.toNat < 16) ∨
        (16 ≤ k.toNat ∧ k.toNat < 24) ∨ (24 ≤ k.toNat ∧ k.toNat < 32) := by omega
    rcases hsplit with h0 | h1 | h2 | h3
    · rw [mem_target_after_target_write_outside target _ 64 0 _ htgt (by decide)
          (by rw [hxNat, h64]; omega)]
      rw [mem_target_after_target_write_outside target _ 56 0 _ htgt (by decide)
          (by rw [hxNat, h56]; omega)]
      rw [mem_target_after_target_write_outside target _ 48 0 _ htgt (by decide)
          (by rw [hxNat, h48]; omega)]
      apply mem_target_zero_inside target _ 40 _ htgt (by decide)
      · rw [hxNat, h40]; omega
      · rw [hxNat, h40]; omega
    · rcases h1 with ⟨h1a, h1b⟩
      rw [mem_target_after_target_write_outside target _ 64 0 _ htgt (by decide)
          (by rw [hxNat, h64]; omega)]
      rw [mem_target_after_target_write_outside target _ 56 0 _ htgt (by decide)
          (by rw [hxNat, h56]; omega)]
      apply mem_target_zero_inside target _ 48 _ htgt (by decide)
      · rw [hxNat, h48]; omega
      · rw [hxNat, h48]; omega
    · rcases h2 with ⟨h2a, h2b⟩
      rw [mem_target_after_target_write_outside target _ 64 0 _ htgt (by decide)
          (by rw [hxNat, h64]; omega)]
      apply mem_target_zero_inside target _ 56 _ htgt (by decide)
      · rw [hxNat, h56]; omega
      · rw [hxNat, h56]; omega
    · rcases h3 with ⟨h3a, h3b⟩
      apply mem_target_zero_inside target _ 64 _ htgt (by decide)
      · rw [hxNat, h64]; omega
      · rw [hxNat, h64]; omega

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rcases hspec with ⟨hno, hnewRec, hnewNat, rfl⟩
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only at h
            let s0 : SvmState := (sadd.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset) newRec
            have hDt0 : s0.readU64 (target + ABI.accLamportsOffset) = 0 :=
              close_s0_target target recipient sadd newRec htgt hrec hdisj
            have hDr0 : s0.readU64 (recipient + ABI.accLamportsOffset) = newRec :=
              close_s0_recipient target recipient sadd newRec
            by_cases hge : 8 ≤
              ((sadd.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRec).readU64 (target + ABI.accDataLenOffset)
            · rw [ite_eq_left hge] at h
              dsimp only [SolanaM.bind] at h
              simp only [LeanSVM.AccountView.ownerPtr, LeanSVM.AccountView.dataPtr,
                UInt64.add_assoc,
                show (ABI.accOwnerOffset + 8 : UInt64) = 48 from rfl,
                show (ABI.accOwnerOffset + 16 : UInt64) = 56 from rfl,
                show (ABI.accOwnerOffset + 24 : UInt64) = 64 from rfl] at h
              let sD : SvmState := s0.writeU64 (target + ABI.accDataOffset) 0
              have hDt : sD.readU64 (target + ABI.accLamportsOffset) = 0 := by
                dsimp only [sD]
                rw [disc_write_target_lamports target s0 htgt]
                exact hDt0
              have hDr : sD.readU64 (recipient + ABI.accLamportsOffset) = newRec := by
                dsimp only [sD]
                rw [disc_write_recipient target recipient s0 htgt hrec hdisj]
                exact hDr0
              have hs' : s' = ((((sD.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
                  (target + ABI.accOwnerOffset) 0).writeU64 (target + 48) 0).writeU64
                  (target + 56) 0).writeU64 (target + 64) 0 := by
                cases h
                dsimp only [sD, s0]
              exact close_tail_spec target recipient sadd sD s' newRec htgt hrec hdisj hDt hDr hnewRec hs'
            · rw [ite_eq_right hge] at h
              dsimp only [SolanaM.bind] at h
              simp only [LeanSVM.AccountView.ownerPtr,
                UInt64.add_assoc,
                show (ABI.accOwnerOffset + 8 : UInt64) = 48 from rfl,
                show (ABI.accOwnerOffset + 16 : UInt64) = 56 from rfl,
                show (ABI.accOwnerOffset + 24 : UInt64) = 64 from rfl] at h
              let sD : SvmState := s0
              have hDt : sD.readU64 (target + ABI.accLamportsOffset) = 0 := hDt0
              have hDr : sD.readU64 (recipient + ABI.accLamportsOffset) = newRec := hDr0
              have hs' : s' = ((((sD.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
                  (target + ABI.accOwnerOffset) 0).writeU64 (target + 48) 0).writeU64
                  (target + 56) 0).writeU64 (target + 64) 0 := by
                cases h
                dsimp only [sD, s0]
              exact close_tail_spec target recipient sadd sD s' newRec htgt hrec hdisj hDt hDr hnewRec hs'
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
