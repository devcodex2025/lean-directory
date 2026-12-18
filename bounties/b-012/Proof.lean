import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem noZeroErr_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s c s' h
  simp only [Bind.bind, SolanaM.bind] at h
  cases hms : m s with
  | err c0 s0 =>
      rw [hms] at h
      have hne : c0 ≠ 0 := hm s c0 s0 hms
      cases h
      exact hne
  | ok a s0 =>
      simp only [hms] at h
      exact hf a s0 c s' h

private theorem noZeroErr_pure {α : Type} (a : α) : NoZeroErr (α := α) (SolanaM.pure a) := by
  intro s c s' h
  unfold SolanaM.pure at h
  cases h

private theorem noZeroErr_fail {α : Type} (code : UInt64) (hcode : code ≠ 0) :
    NoZeroErr (α := α) (SolanaM.fail code) := by
  intro s c s' h
  unfold SolanaM.fail at h
  cases h
  exact hcode

private theorem noZeroErr_require (cond : Bool) (code : UInt64) (hcode : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
    exact hcode
  · simp only [↓reduceIte, SolanaM.pure] at h
    cases h

private theorem noZeroErr_rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) := by
  intro s c s' h
  unfold rawLoadU64 at h
  cases h

private theorem noZeroErr_rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) := by
  intro s c s' h
  unfold rawLoadU8 at h
  cases h

private theorem noZeroErr_loadU64 (ptr off : UInt64) : NoZeroErr (loadU64 ptr off) := by
  intro s c s' h
  unfold loadU64 at h
  cases h

private theorem noZeroErr_numAccounts (input : Ptr) : NoZeroErr (Input.numAccounts input) := by
  intro s c s' h
  unfold Input.numAccounts at h
  cases h

private theorem noZeroErr_skipAccounts (cursor : Ptr) (remaining : UInt64) :
    NoZeroErr (Input.skipAccounts cursor remaining) := by
  intro s c s' h
  suffices ∀ (n : Nat) (cur : Ptr) (r : UInt64), r.toNat = n →
      ∀ s c s', Input.skipAccounts cur r s = .err c s' → c ≠ 0 from
    this remaining.toNat cursor remaining rfl s c s' h
  intro n
  induction n with
  | zero =>
      intro cur r hr s c s' h
      have hr0 : r = 0 := UInt64.toNat_inj.mp (by simpa using hr)
      subst r
      rw [Input.skipAccounts] at h
      simp [Pure.pure, SolanaM.pure] at h
  | succ k ih =>
      intro cur r hr s c s' h
      have hne : r ≠ 0 := by intro h0; subst h0; simp at hr
      rw [Input.skipAccounts] at h
      simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at h
      rw [AccountView.nextCursor_exact] at h
      simp only at h
      have hsub : (r - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
        omega
      exact ih _ (r - 1) hsub s c s' h

private theorem parse2_noZeroErr (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  intro s c s' h
  unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  by_cases hn : s.readU64 input >= 2
  · simp only [hn, decide_true, ↓reduceIte, SolanaM.pure] at h
    cases hna : AccountView.nextCursor (Input.firstAccount input) s with
    | err c1 s1 =>
        have hok := AccountView.nextCursor_exact (Input.firstAccount input) s
        rw [hna] at hok; cases hok
    | ok a s1 =>
        have hs1 : s1 = s := ((nextCursor_ok_iff _ _ s s1).mp hna).1
        subst s1
        simp only [hna] at h
        cases hnb : AccountView.nextCursor a s with
        | err c2 s2 =>
            have hok := AccountView.nextCursor_exact a s
            rw [hnb] at hok; cases hok
        | ok b s2 =>
            have hs2 : s2 = s := ((nextCursor_ok_iff _ _ s s2).mp hnb).1
            subst s2
            simp only [hnb] at h
            cases hsk : Input.skipAccounts b (s.readU64 input - 2) s with
            | err c3 s3 =>
                have hne := noZeroErr_skipAccounts b (s.readU64 input - 2) s c3 s3 hsk
                simp only [hsk] at h
                cases h
                exact hne
            | ok d s3 =>
                simp only [hsk] at h
                cases h
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
    decide

private theorem noZeroErr_nextCursor (acc : AccountView) : NoZeroErr (AccountView.nextCursor acc) := by
  intro s c s' h
  rw [AccountView.nextCursor_exact] at h
  cases h

private theorem noZeroErr_isSigner (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) := by
  intro s c s' h
  unfold AccountView.isSigner at h
  simp [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.pure, Pure.pure] at h

private theorem noZeroErr_isWritable (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) := by
  intro s c s' h
  unfold AccountView.isWritable at h
  simp [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.pure, Pure.pure] at h

private theorem noZeroErr_readDataU64 (acc : AccountView) (off : UInt64) :
    NoZeroErr (AccountView.readDataU64 acc off) := by
  intro s c s' h
  unfold AccountView.readDataU64 at h
  cases h

private theorem noZeroErr_dataLen (acc : AccountView) :
    NoZeroErr (AccountView.dataLen acc) := by
  intro s c s' h
  unfold AccountView.dataLen at h
  cases h

private theorem noZeroErr_writeDataU64 (acc : AccountView) (off v : UInt64) :
    NoZeroErr (AccountView.writeDataU64 acc off v) := by
  intro s c s' h
  unfold AccountView.writeDataU64 at h
  cases h

private theorem noZeroErr_pubkeyEq (p1 p2 : Ptr) : NoZeroErr (pubkeyEq p1 p2) := by
  intro s c s' h
  have hok : pubkeyEq p1 p2 s = .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
    (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩
  rw [hok] at h
  cases h

private theorem noZeroErr_pubkeyCopy (dst src : Ptr) : NoZeroErr (pubkeyCopy dst src) := by
  intro s c s' h
  unfold pubkeyCopy at h
  simp [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at h

private theorem noZeroErr_requireKeyEq (p1 p2 err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  refine noZeroErr_bind (noZeroErr_pubkeyEq p1 p2) ?_
  intro eq
  exact noZeroErr_require eq err herr

private theorem noZeroErr_requireNonDup (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  refine noZeroErr_bind (noZeroErr_rawLoadU8 acc) ?_
  intro d
  exact noZeroErr_require _ err herr

private theorem noZeroErr_requireSigner (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  refine noZeroErr_bind (noZeroErr_isSigner acc) ?_
  intro ok
  exact noZeroErr_require ok err herr

private theorem noZeroErr_requireWritable (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  refine noZeroErr_bind (noZeroErr_isWritable acc) ?_
  intro ok
  exact noZeroErr_require ok err herr

private theorem noZeroErr_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h
    decide
  · split at h
    · cases h
      decide
    · split at h
      · cases h
        decide
      · split at h
        · cases h
          decide
        · unfold SolanaM.pure at h
          cases h

private theorem noZeroErr_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZeroErr (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine noZeroErr_bind (noZeroErr_requireSigner quota Err.missingRequiredSignature (by decide)) ?_
  intro u1
  refine noZeroErr_bind (noZeroErr_readDataU64 quota 0) ?_
  intro version
  refine noZeroErr_bind (noZeroErr_require (version == 0) Err.accountAlreadyInitialized (by decide)) ?_
  intro u2
  refine noZeroErr_bind (noZeroErr_require (perRequest != 0 && perRequest <= budget) Err.invalidArgument (by decide)) ?_
  intro u3
  refine noZeroErr_bind (noZeroErr_pubkeyCopy _ _) ?_
  intro u4
  refine noZeroErr_bind (noZeroErr_writeDataU64 quota Foundra.SpendQuota.budgetOffset budget) ?_
  intro u5
  refine noZeroErr_bind (noZeroErr_writeDataU64 quota Foundra.SpendQuota.perRequestOffset perRequest) ?_
  intro u6
  refine noZeroErr_bind (noZeroErr_writeDataU64 quota Foundra.SpendQuota.reservedOffset 0) ?_
  intro u7
  refine noZeroErr_bind (noZeroErr_writeDataU64 quota Foundra.SpendQuota.sequenceOffset 1) ?_
  intro u8
  exact noZeroErr_writeDataU64 quota 0 1

private theorem noZeroErr_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine noZeroErr_bind (noZeroErr_readDataU64 quota 0) ?_
  intro version
  refine noZeroErr_bind (noZeroErr_require (version == 1) Err.uninitializedAccount (by decide)) ?_
  intro u1
  refine noZeroErr_bind (noZeroErr_requireKeyEq _ _ Err.incorrectProgramId (by decide)) ?_
  intro u2
  refine noZeroErr_bind (noZeroErr_readDataU64 quota Foundra.SpendQuota.budgetOffset) ?_
  intro budget
  refine noZeroErr_bind (noZeroErr_readDataU64 quota Foundra.SpendQuota.perRequestOffset) ?_
  intro perRequest
  refine noZeroErr_bind (noZeroErr_readDataU64 quota Foundra.SpendQuota.reservedOffset) ?_
  intro reserved
  refine noZeroErr_bind (noZeroErr_readDataU64 quota Foundra.SpendQuota.sequenceOffset) ?_
  intro expected
  refine noZeroErr_bind (noZeroErr_reserve budget perRequest reserved expected sequence amount) ?_
  intro values
  refine noZeroErr_bind (noZeroErr_writeDataU64 quota Foundra.SpendQuota.reservedOffset values.1) ?_
  intro u3
  exact noZeroErr_writeDataU64 quota Foundra.SpendQuota.sequenceOffset values.2

private theorem noZeroErr_entrypoint (input : Ptr) :
    NoZeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine noZeroErr_bind (noZeroErr_numAccounts input) ?_
  intro count
  refine noZeroErr_bind (noZeroErr_require (count == 2) Err.invalidArgument (by decide)) ?_
  intro u1
  refine noZeroErr_bind (parse2_noZeroErr input) ?_
  intro tup
  rcases tup with ⟨quota, authority, ix, programId⟩
  refine noZeroErr_bind (noZeroErr_require (ix.len == 24) Err.invalidInstructionData (by decide)) ?_
  intro u2
  refine noZeroErr_bind (noZeroErr_requireNonDup quota Err.invalidAccountData (by decide)) ?_
  intro u3
  refine noZeroErr_bind (noZeroErr_requireNonDup authority Err.invalidAccountData (by decide)) ?_
  intro u4
  refine noZeroErr_bind (noZeroErr_requireWritable quota Err.invalidAccountData (by decide)) ?_
  intro u5
  refine noZeroErr_bind (noZeroErr_requireSigner authority Err.missingRequiredSignature (by decide)) ?_
  intro u6
  refine noZeroErr_bind (noZeroErr_requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner (by decide)) ?_
  intro u7
  refine noZeroErr_bind (noZeroErr_dataLen quota) ?_
  intro size
  refine noZeroErr_bind (noZeroErr_require (size == Foundra.SpendQuota.quotaSize) Err.invalidAccountData (by decide)) ?_
  intro u8
  refine noZeroErr_bind (noZeroErr_loadU64 ix.ptr 0) ?_
  intro operation
  refine noZeroErr_bind (noZeroErr_loadU64 ix.ptr 8) ?_
  intro first
  refine noZeroErr_bind (noZeroErr_loadU64 ix.ptr 16) ?_
  intro second
  by_cases hop1 : (operation == 1) = true
  · simp only [hop1]
    exact noZeroErr_initializeQuota quota authority first second
  · simp only [hop1]
    by_cases hop2 : (operation == 2) = true
    · simp only [hop2]
      exact noZeroErr_reserveQuota quota authority first second
    · simp only [hop2]
      exact noZeroErr_fail Err.invalidInstructionData (by decide)


private theorem parse2_info (input authority : Ptr) (state s' : SvmState)
    (quota auth : AccountView) (ix : ByteSlice) (pid : Ptr)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (hp : Input.parse2 input state = .ok (quota, auth, ix, pid) s') :
    s' = state ∧ quota = Input.firstAccount input ∧ auth = authority := by
  unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require at hp
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hp
  by_cases hn : state.readU64 input >= 2
  · simp only [hn, decide_true, ↓reduceIte, SolanaM.pure, second] at hp
    cases hna : AccountView.nextCursor authority state with
    | err c s1 => simp only [hna] at hp; cases hp
    | ok a s1 =>
      have hs1 : s1 = state := ((nextCursor_ok_iff authority a state s1).mp hna).1
      subst s1
      simp only [hna] at hp
      cases hsk : Input.skipAccounts a (state.readU64 input - 2) state with
      | err c s2 => simp only [hsk] at hp; cases hp
      | ok b s2 =>
        have hs2 : s2 = state := Input.skipAccounts_preserves_state a (state.readU64 input - 2) state s2 b hsk
        subst s2
        simp only [hsk] at hp
        cases hp
        simp
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hp
    cases hp

private theorem reserveQuota_key_eq (quota authority : AccountView) (sequence amount : UInt64)
    (state s' : SvmState)
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount state = .ok () s') :
    readPubkey state (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  unfold Foundra.SpendQuota.reserveQuota at h
  rw [bind_ok_iff] at h
  rcases h with ⟨version, s1, hver, h⟩
  unfold AccountView.readDataU64 rawLoadU64 at hver
  cases hver
  rw [bind_ok_iff] at h
  rcases h with ⟨u, s2, hreq, h⟩
  obtain ⟨_, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hreq
  subst s2
  rw [bind_ok_iff] at h
  rcases h with ⟨u2, s3, hke, h⟩
  exact ((requireKeyEq_ok_iff _ _ _ _ _).mp hke).1

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  cases he : Foundra.SpendQuota.entrypoint input state with
  | err c s' =>
    simp [SolanaM.runEntry, he] at accepted
    exact (noZeroErr_entrypoint input state c s' he accepted.1).elim
  | ok u s' =>
    simp [SolanaM.runEntry, he] at accepted
    unfold Foundra.SpendQuota.entrypoint at he
    rw [bind_ok_iff] at he
    rcases he with ⟨count, s1, hcount, he⟩
    cases hcount
    rw [bind_ok_iff] at he
    rcases he with ⟨u1, s2, hreq1, he⟩
    obtain ⟨hc1, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hreq1
    subst s2
    rw [bind_ok_iff] at he
    rcases he with ⟨tup, s3, hparse, he⟩
    rcases tup with ⟨quota, auth, ix, pid⟩
    dsimp only at he
    obtain ⟨hs3, hq, ha⟩ := parse2_info input authority state s3 quota auth ix pid second hparse
    subst s3
    subst quota
    subst auth
    rw [bind_ok_iff] at he
    rcases he with ⟨u2, s4, hreq2, he⟩
    obtain ⟨hc2, hs4⟩ := (require_ok_iff _ _ _ _ _).mp hreq2
    subst s4
    rw [bind_ok_iff] at he
    rcases he with ⟨u3, s5, hnd1, he⟩
    obtain ⟨hnd1', hs5⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd1
    subst s5
    rw [bind_ok_iff] at he
    rcases he with ⟨u4, s6, hnd2, he⟩
    obtain ⟨hnd2', hs6⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd2
    subst s6
    rw [bind_ok_iff] at he
    rcases he with ⟨u5, s7, hwr, he⟩
    obtain ⟨hwr', hs7⟩ := (requireWritable_ok_iff _ _ _ _).mp hwr
    subst s7
    rw [bind_ok_iff] at he
    rcases he with ⟨u6, s8, hsr, he⟩
    obtain ⟨hsr', hs8⟩ := (requireSigner_ok_iff _ _ _ _).mp hsr
    subst s8
    rw [bind_ok_iff] at he
    rcases he with ⟨u7, s9, hke, he⟩
    obtain ⟨hke', hs9⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hke
    subst s9
    rw [bind_ok_iff] at he
    rcases he with ⟨size, s10, hsize, he⟩
    unfold AccountView.dataLen rawLoadU64 at hsize
    cases hsize
    rw [bind_ok_iff] at he
    rcases he with ⟨u8, s11, hreq3, he⟩
    obtain ⟨hc3, hs11⟩ := (require_ok_iff _ _ _ _ _).mp hreq3
    subst s11
    rw [bind_ok_iff] at he
    rcases he with ⟨operation, s12, hop, he⟩
    obtain ⟨hopv, hs12⟩ := (loadU64_ok_iff _ _ _ _ _).mp hop
    subst s12
    rw [bind_ok_iff] at he
    rcases he with ⟨first, s13, hfirst, he⟩
    obtain ⟨hfirstv, hs13⟩ := (loadU64_ok_iff _ _ _ _ _).mp hfirst
    subst s13
    rw [bind_ok_iff] at he
    rcases he with ⟨second, s14, hsecond, he⟩
    obtain ⟨hsecondv, hs14⟩ := (loadU64_ok_iff _ _ _ _ _).mp hsecond
    subst s14
    by_cases hop1 : (operation == 1) = true
    · simp only [hop1, ↓reduceIte] at he
      exfalso
      have hinit : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) ≠ 0 := by
        rw [initialized]; decide
      have hrej := Foundra.SpendQuota.initializeQuotaRejectsInitialized
        (Input.firstAccount input) authority first second state hinit
      simp [SolanaM.runEntry, he] at hrej
    · simp only [hop1] at he
      by_cases hop2 : (operation == 2) = true
      · simp only [hop2, ↓reduceIte] at he
        exact ⟨hsr', reserveQuota_key_eq (Input.firstAccount input) authority first second state s' he⟩
      · simp only [hop2] at he
        cases he
