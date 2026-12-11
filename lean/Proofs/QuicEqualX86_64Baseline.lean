import Expected.QuicEqualX86_64Baseline
import Proofs.QuicEqualX86_64
import Proofs.QuicEqualBaseline
import Proofs.QuicEqualCall

namespace Quic.Equal.X86_64
open X86 Quic.Baseline Quic.Put24.Contract Registered
set_option maxHeartbeats 1600000

private theorem codeLength (os : OS) : activeBytes os.profile = 68 := by cases os <;> rfl
private theorem textLength (os : OS) : Registered.textSize os.profile = 68 := by cases os <;> rfl

private theorem stackLength (os : OS) : os.profile.stack = 8 := by cases os <;> rfl
private theorem offsetAt (base : Address) (i : Nat) (small : i < 68) :
    (address base i - base).toNat = i := by
  have cancel : address base i - base = BitVec.ofNat 64 i := by unfold address; bv_omega
  rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem wholeRun {base resume s t u events events'}
    (first : Executes base events s t) (second : Executes base events' s u)
    (ret : t.rip = resume) (ret' : u.rip = resume)
    (apart : ∀ event ∈ events, (event : Registered.Event).pc ≠ resume)
    (apart' : ∀ event ∈ events', (event : Registered.Event).pc ≠ resume) : events = events' ∧ t = u := by
  induction first generalizing events' u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | @next tail source dest op _ _ later =>
      have pc : (observation op s).pc = s.rip := by unfold observation; split <;> rfl
      exact (apart' _ (by simp) (pc.trans ret)).elim
  | @next ev source dest op alive fetched rest ih =>
    cases second with
    | stop =>
      have pc : (observation op source).pc = source.rip := by unfold observation; split <;> rfl
      exact (apart _ (by simp) (pc.trans ret')).elim
    | @next ev' _ _ op' _ fetched' tail =>
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, rfl⟩ := ih tail ret ret'
        (fun event h => apart event (List.mem_cons_of_mem _ h))
        (fun event h => apart' event (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

private abbrev ReadSafe (os : OS) (k : Registered.Public) (r : Option (Address × Nat)) : Prop :=
  ∀ a w, r = some (a,w) → ∃ r ∈ dataReads os.profile k, InsideAccess r a w

private abbrev WriteSafe (k : Registered.Public) (w : Option (Address × Nat)) : Prop :=
  ∀ a n, w = some (a,n) → InsideAccess (resultRegion k) a n

private theorem safeSite (os : OS) (k : Registered.Public) {loans} (leases : Leases os.profile k loans)
    (i : Nat) (inside : i < 68) (fit : i + widthAt i ≤ 68) (r w : Option (Address × Nat))
    (read : ReadSafe os k r) (write : WriteSafe k w) :
    SafeEvent os.profile k (atOffset k.entry i r w) := by
  refine ⟨?_, read, write, ?_⟩
  · change InsideAccess (region k.entry (activeBytes os.profile)) (address k.entry i) (widthAt i)
    apply within _ _ _ _ leases.codeValid <;> rw [codeLength] <;> omega
  · change (address k.entry i - k.entry).toNat < Registered.textSize os.profile
    rw [offsetAt _ _ inside, textLength]
    omega

private theorem addresses (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i + 1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readFirst (os : OS) (k : Registered.Public) {loans} (leases : Leases os.profile k loans)
    (i : Nat) (inside : i < k.count) : ReadSafe os k (some (address k.a i, 1)) := by
  intro a w eq
  cases eq
  have mem : region k.a k.count ∈ dataReads os.profile k := by simp [dataReads]
  exact ⟨_, mem, within _ _ _ _ (leases.readsValid _ mem) inside (by omega)⟩

private theorem readSecond (os : OS) (k : Registered.Public) {loans} (leases : Leases os.profile k loans)
    (i : Nat) (inside : i < k.count) : ReadSafe os k (some (address k.b i, 1)) := by
  intro a w eq
  cases eq
  have mem : region k.b k.count ∈ dataReads os.profile k := by simp [dataReads]
  exact ⟨_, mem, within _ _ _ _ (leases.readsValid _ mem) inside (by omega)⟩

private theorem readCount (os : OS) (k : Registered.Public) :
    ReadSafe os k (some (k.countPointer, 8)) := by
  intro a w eq
  cases eq
  exact ⟨_, by simp [dataReads], permitsBase _ _⟩

private theorem writeResult (k : Registered.Public) : WriteSafe k (some (k.output, 8)) := by
  intro a w eq
  cases eq
  apply permitsBase

private theorem readStack (os : OS) (k : Registered.Public) :
    ReadSafe os k (some (k.stack, 8)) := by
  intro a w eq
  cases eq
  refine ⟨region k.stack os.profile.stack, by simp [dataReads], ?_⟩
  rw [stackLength]
  exact permitsBase _ _

private theorem noRead (os : OS) (k : Registered.Public) : ReadSafe os k none := by
  intro _ _ eq
  cases eq

private theorem noWrite (k : Registered.Public) : WriteSafe k none := by
  intro _ _ eq
  cases eq

private theorem safeLoop (os : OS) (k : Registered.Public) {loans} (leases : Leases os.profile k loans)
    (start n : Nat) (fit : start + n ≤ k.count) :
    ∀ e ∈ loopTrace k.entry (address k.a start) (address k.b start) k.output k.stack n,
      SafeEvent os.profile k e := by
  induction n generalizing start with
  | zero =>
    intro e mem
    simp only [loopTrace, conclusion, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeSite os k leases _ (by decide) (by decide) _ _ (noRead os k) (writeResult k)
            | exact safeSite os k leases _ (by decide) (by decide) _ _ (noRead os k) (noWrite k)
            | exact safeSite os k leases _ (by decide) (by decide) _ _ (readStack os k) (noWrite k)
  | succ n ih =>
    intro e mem
    rw [loopTrace, List.mem_append] at mem
    rcases mem with head | tail
    · have first := readFirst os k leases start (by omega)
      have second := readSecond os k leases start (by omega)
      simp only [iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeSite os k leases _ (by decide) (by decide) _ _ first (noWrite k)
              | exact safeSite os k leases _ (by decide) (by decide) _ _ second (noWrite k)
              | exact safeSite os k leases _ (by decide) (by decide) _ _ (noRead os k) (noWrite k)
    · rw [addresses, addresses] at tail
      exact ih (start + 1) (by omega) e tail

private theorem traceSafe (os : OS) (load : Load os.profile) (s : PlatformState) (h : Admitted os load s) :
    ∀ e ∈ observedTrace (key (os := os) load s), SafeEvent os.profile (key (os := os) load s) e := by
  obtain ⟨loans, held⟩ := h.leases
  let k := key (os := os) load s
  intro e mem
  change e ∈ atOffset k.entry 0 (some (k.countPointer, 8)) :: atOffset k.entry 3 ::
    loopTrace k.entry k.a k.b k.output k.stack k.count at mem
  rcases List.mem_cons.mp mem with same | rest
  · subst e
    exact safeSite os k held 0 (by decide) (by decide) _ _ (readCount os k) (noWrite k)
  · rcases List.mem_cons.mp rest with same | tail
    · subst e
      exact safeSite os k held 3 (by decide) (by decide) _ _ (noRead os k) (noWrite k)
    · exact safeLoop os k held 0 k.count (by omega) e (by simpa [address] using tail)

private theorem nativeEntry (os : OS) (load : Load os.profile) (s : PlatformState) (h : Admitted os load s) :
    Entry load.actualEntry s.cpu := by
  have canonicalReturn : canonical (s.cpu.mem.readSize .q s.cpu.regs.rsp) = true := by
    rw [h.link]
    exact h.returnTarget
  obtain ⟨loans, held⟩ := h.leases
  let k := key (os := os) load s
  have stackMem : region k.stack os.profile.stack ∈ dataReads os.profile k := by simp [dataReads]
  refine ⟨h.pc, h.live, h.imageLoaded, h.loopTarget, h.exitTarget, canonicalReturn, ?_, ?_⟩
  · intro i hi j hj
    exact separated _ _ _ _ held.outputValid held.codeValid
      (held.resultSeparate (code os.profile k) (List.mem_cons_self ..)) i j hi (by rwa [codeLength])
  · intro i hi j hj
    exact separated _ _ _ _ held.outputValid (held.readsValid _ stackMem)
      (held.resultSeparate _ (List.mem_cons_of_mem _ stackMem)) i j hi (by rwa [stackLength])

private theorem executed (os : OS) (load : Load os.profile) (s : PlatformState) (h : Admitted os load s) :
    ∃ out, Observes (os := os) load s (observedTrace (key (os := os) load s)) out ∧
      (observedTrace (key (os := os) load s)).length = 10 * (key (os := os) load s).count + 12 ∧
      out.cpu.ms = none ∧ out.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ ambient out.cpu = ambient s.cpu ∧
      outputOnly (os := os) load s out := by
  obtain ⟨cpu, ran, len, ret, live, rax, rdx, r8, r9, rdi, rsi, rsp, rcx, flags, frame, oracle, cursor, mem⟩ :=
    fetchedCall load.actualEntry s.cpu (nativeEntry os load s h)
  refine ⟨⟨cpu, s.access⟩, ⟨ran, ret.trans h.link, rfl, ?_⟩, len, live, rsp, frame,
    rax, rdx, r8, r9, rdi, rsi, rcx, flags, oracle, cursor, mem⟩
  intro event hm
  obtain ⟨fetch, read, write, inside⟩ := traceSafe os load s h event hm
  refine ⟨?_, h.codeExec _ _ fetch, ?_, fun a w eq => h.dataWrite _ _ (write a w eq)⟩
  · intro equal
    rw [equal, textLength] at inside
    change (continuation load - load.actualEntry).toNat < 68 at inside
    have outside := h.resumedOutside
    omega
  · intro a w eq
    obtain ⟨region, member, contained⟩ := read a w eq
    exact h.dataRead region member a w contained

private theorem observedFacts (os : OS) (load : Load os.profile) (s t : PlatformState)
    (trace : List Registered.Event) (h : Admitted os load s) (run : Observes (os := os) load s trace t) :
    trace = observedTrace (key (os := os) load s) ∧ t.cpu.rip = continuation load ∧
      t.cpu.ms = none ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ ambient t.cpu = ambient s.cpu ∧
      t.access = s.access ∧ outputOnly (os := os) load s t := by
  obtain ⟨out, ⟨first, ret, outAccess, apart⟩, _, live, sp, frame, only⟩ := executed os load s h
  obtain ⟨second, ret', tAccess, apart'⟩ := run
  obtain ⟨same, eqCpu⟩ := wholeRun first second ret ret' (fun e hm => (apart e hm).1)
    (fun e hm => (apart' e hm).1)
  have stateEq : out = t := by
    cases out
    cases t
    cases eqCpu
    cases outAccess.trans tAccess.symm
    rfl
  subst out
  exact ⟨same.symm, ret', live, sp, frame, tAccess, only⟩

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]

private theorem positiveFetch (k : Registered.Public) :
    ∀ e ∈ observedTrace k, 0 < e.fetch := by
  have loopWidths : ∀ a b n, ∀ e ∈ loopTrace k.entry a b k.output k.stack n, 0 < e.fetch := by
    intro a b n
    induction n generalizing a b with
    | zero =>
      intro e h
      simp only [loopTrace, conclusion, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atOffset, widthAt]
    | succ n ih =>
      intro e h
      rw [loopTrace, List.mem_append] at h
      rcases h with h | h
      · simp only [iteration, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atOffset, widthAt]
      · exact ih _ _ e h
  intro e hm
  change e ∈ atOffset k.entry 0 (some (k.countPointer, 8)) :: atOffset k.entry 3 ::
    loopTrace k.entry k.a k.b k.output k.stack k.count at hm
  rcases List.mem_cons.mp hm with rfl | rem
  · simp [atOffset, widthAt]
  · rcases List.mem_cons.mp rem with rfl | loop
    · simp [atOffset, widthAt]
    · exact loopWidths _ _ _ e loop

private theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply completed
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.2.1
  · intro l s trace t h run
    have only := (observedFacts os l s t trace h run).2.2.2.2.2.2
    change t.cpu.mem.readSize .q s.cpu.regs.rcx = _
    rw [only.2.2.2.2.2.2.2.2.2.2]
    apply roundtrip_readSize_writeSize_q
  · intro l s trace t h run event hm
    change event ∈ trace at hm
    rw [(observedFacts os l s t trace h run).1] at hm
    exact traceSafe os l s h event hm
  · intro l s h
    obtain ⟨loans, held⟩ := h.leases
    exact ⟨loans, held, held⟩
  · intro l s trace t h run
    obtain ⟨_, ret, live, sp, frame, access, only⟩ := observedFacts os l s t trace h run
    constructor
    · intro a apart
      change t.cpu.mem.read a = _
      rw [only.2.2.2.2.2.2.2.2.2.2]
      apply roundtrip_writeN_frame
      intro j hj
      exact (apart j hj).symm
    · refine ⟨ret, live, sp, frame, access, ?_⟩
      rw [sp]
      exact continueEqual os.profile l _ _ _ _ _ (t.cpu.mem.readSize .q) h.linked
  · refine ⟨?_, ?_⟩
    · intro l s h
      obtain ⟨out, run, _⟩ := executed os l s h
      exact ⟨_, out, run⟩
    · intro l s trace t h run
      obtain ⟨_, _, len, _⟩ := executed os l s h
      change trace.length ≤ 10 * (key (os := os) l s).count + 12
      rw [(observedFacts os l s t trace h run).1, len]
      exact Nat.le_refl _
  · intro l s trace t l' s' trace' t' h h' run run' same
    change key (os := os) l s = key (os := os) l' s' at same
    exact (observedFacts os l s t trace h run).1.trans
      ((congrArg observedTrace same).trans (observedFacts os l' s' t' trace' h' run').1.symm)
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.2
  · intro l s trace t h run
    change (List.filterMap (fun e : Registered.Event => if 0 < e.fetch then none else some ExternalAction.os) trace) = []
    rw [(observedFacts os l s t trace h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e hm
    rw [if_pos (positiveFetch _ e hm)]

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Equal.X86_64
