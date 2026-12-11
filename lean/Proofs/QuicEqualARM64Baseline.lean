import Expected.QuicEqualARM64Baseline
import Proofs.QuicEqualARM64
import Proofs.QuicEqualBaseline
import Proofs.QuicEqualCall

namespace Quic.Equal.ARM64
open Arm64 Quic.Baseline Quic.Put24.Contract Registered
set_option maxHeartbeats 1600000

private theorem codeLength (os : OS) : activeBytes os.profile = 68 := by cases os <;> rfl
private theorem textLength (os : OS) : textSize os.profile = 68 := by cases os <;> rfl

private theorem offsetAt (base : Address) (i : Nat) (small : i < 17) :
    (site base i - base).toNat = 4 * i := by
  have cancel : site base i - base = BitVec.ofNat 64 (4 * i) := by
    unfold site address
    bv_omega
  rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem wholeRun {base resume s t u events events'}
    (first : Executes base events s t) (second : Executes base events' s u)
    (ret : t.pc = resume) (ret' : u.pc = resume)
    (apart : ∀ event ∈ events, (event : Event).1 ≠ resume)
    (apart' : ∀ event ∈ events', (event : Event).1 ≠ resume) : events = events' ∧ t = u := by
  induction first generalizing events' u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | @next tail source dest op _ _ later =>
      have pc : (observation op s).1 = s.pc := by cases op <;> rfl
      exact (apart' _ (by simp) (pc.trans ret)).elim
  | @next ev source dest op alive fetched rest ih =>
    cases second with
    | stop =>
      have pc : (observation op source).1 = source.pc := by cases op <;> rfl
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
    (i : Nat) (inside : i < 17) (r w : Option (Address × Nat))
    (read : ReadSafe os k r) (write : WriteSafe k w) :
    SafeEvent os.profile k (observedEvent (site k.entry i, r, w)) := by
  refine ⟨?_, read, write, ?_⟩
  · change InsideAccess (region k.entry (activeBytes os.profile)) (address k.entry (4 * i)) 4
    apply within _ _ _ _ leases.codeValid <;> rw [codeLength] <;> omega
  · change (site k.entry i - k.entry).toNat < textSize os.profile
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

private theorem safeLoop (os : OS) (k : Registered.Public) {loans} (leases : Leases os.profile k loans)
    (start n : Nat) (fit : start + n ≤ k.count) :
    ∀ e ∈ loopTrace k.entry (address k.a start) (address k.b start) k.output n,
      SafeEvent os.profile k (observedEvent e) := by
  induction n generalizing start with
  | zero =>
    intro e mem
    simp only [loopTrace, conclusion, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeSite os k leases _ (by decide) _ _ (by intro _ _ eq; cases eq) (writeResult k)
            | exact safeSite os k leases _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
  | succ n ih =>
    intro e mem
    rw [loopTrace, List.mem_append] at mem
    rcases mem with head | tail
    · have first := readFirst os k leases start (by omega)
      have second := readSecond os k leases start (by omega)
      simp only [iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeSite os k leases _ (by decide) _ _ first (by intro _ _ eq; cases eq)
              | exact safeSite os k leases _ (by decide) _ _ second (by intro _ _ eq; cases eq)
              | exact safeSite os k leases _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
    · rw [addresses, addresses] at tail
      exact ih (start + 1) (by omega) e tail

private theorem traceSafe (os : OS) (load : Load os.profile) (s : State) (h : Admitted os load s) :
    ∀ e ∈ traceAt load.actualEntry s, SafeEvent os.profile (key (os := os) load s) (observedEvent e) := by
  obtain ⟨loans, held⟩ := h.leases
  let k := key (os := os) load s
  intro e mem
  change e ∈ (k.entry, some (k.countPointer, 8), none) :: (site k.entry 1, none, none) ::
    loopTrace k.entry k.a k.b k.output k.count at mem
  rcases List.mem_cons.mp mem with same | rest
  · subst e
    have safe := safeSite os k held 0 (by decide) (some (k.countPointer, 8)) none (readCount os k) (by intro _ _ eq; cases eq)
    simpa [site, address] using safe
  · rcases List.mem_cons.mp rest with same | tail
    · subst e
      exact safeSite os k held 1 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
    · exact safeLoop os k held 0 k.count (by omega) e (by simpa [address] using tail)

private theorem nativeEntry (os : OS) (load : Load os.profile) (s : State) (h : Admitted os load s) :
    Entry load.actualEntry s := by
  refine ⟨h.pc, h.running, h.image, h.countRead, h.firstRead, h.secondRead, h.outputWrite, ?_⟩
  obtain ⟨loans, held⟩ := h.leases
  let k := key (os := os) load s
  change Leases os.profile k loans at held
  intro i hi j hj
  have apart := separated _ _ _ _ held.outputValid held.codeValid
    (held.resultSeparate (code os.profile k) (by simp)) i j hi (by rwa [codeLength])
  exact apart

private theorem executed (os : OS) (load : Load os.profile) (s : State) (h : Admitted os load s) :
    ∃ out, Observes (os := os) load s (observedTrace (key (os := os) load s)) out ∧
      (traceAt load.actualEntry s).length = 7 * (key (os := os) load s).count + 11 ∧
      out.status = .Running ∧ Frame s out ∧ outputOnly (os := os) load s out := by
  obtain ⟨out, ran, len, ret, live, status, b, n, output, mem, frame, clear⟩ :=
    fetchedCall load.actualEntry s (nativeEntry os load s h)
  refine ⟨out, ⟨traceAt load.actualEntry s, ran, rfl, ret.trans h.link, ?_⟩,
    len, live, frame, clear, status, b, output, n, mem⟩
  intro event hm equal
  have inside := (traceSafe os load s h event hm).2.2.2
  change (event.1 - load.actualEntry).toNat < textSize os.profile at inside
  rw [equal, textLength] at inside
  have outside := h.resumedOutside
  omega

private theorem observedFacts (os : OS) (load : Load os.profile) (s t : State)
    (trace : List Registered.Event) (h : Admitted os load s) (run : Observes (os := os) load s trace t) :
    trace = observedTrace (key (os := os) load s) ∧ t.pc = continuation load ∧
      t.status = .Running ∧ Frame s t ∧ outputOnly (os := os) load s t := by
  obtain ⟨out, ⟨expected, first, heq, ret, apart⟩, _, live, frame, only⟩ := executed os load s h
  obtain ⟨events, second, teq, ret', apart'⟩ := run
  obtain ⟨rfl, rfl⟩ := wholeRun first second ret ret' apart apart'
  exact ⟨teq.trans heq.symm, ret, live, frame, only⟩

private theorem wordRoundtrip (m : Memory) (a x : Address) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply completed
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.1
  · intro l s trace t h run
    have mem := (observedFacts os l s t trace h run).2.2.2.2.2.2.2.2.2
    change t.mem.read64 (getOutput s) = _
    rw [mem]
    apply wordRoundtrip
  · intro l s trace t h run event hm
    have eq := (observedFacts os l s t trace h run).1
    change event ∈ trace at hm
    rw [eq] at hm
    obtain ⟨native, present, rfl⟩ := List.mem_map.mp hm
    exact traceSafe os l s h native present
  · intro l s h
    obtain ⟨loans, held⟩ := h.leases
    exact ⟨loans, held, held⟩
  · intro l s trace t h run
    obtain ⟨_, ret, live, frame, only⟩ := observedFacts os l s t trace h run
    constructor
    · intro a apart
      change t.mem.read8 a = _
      rw [only.2.2.2.2.2]
      have h0 := apart 0 (by decide)
      have h1 := apart 1 (by decide)
      have h2 := apart 2 (by decide)
      have h3 := apart 3 (by decide)
      have h4 := apart 4 (by decide)
      have h5 := apart 5 (by decide)
      have h6 := apart 6 (by decide)
      have h7 := apart 7 (by decide)
      simp [address] at h0 h1 h2 h3 h4 h5 h6 h7
      simp [key, Memory.read8, Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]
    · have sp := congrArg State.sp frame.2
      exact ⟨ret, live, sp, frame, continueEqual os.profile l _ _ _ _ _ t.mem.read64 h.linked⟩
  · refine ⟨?_, ?_⟩
    · intro l s h
      obtain ⟨out, run, _⟩ := executed os l s h
      exact ⟨_, out, run⟩
    · intro l s trace t h run
      obtain ⟨out, _, len, _⟩ := executed os l s h
      have eq := (observedFacts os l s t trace h run).1
      change trace.length ≤ 7 * (key (os := os) l s).count + 11
      rw [eq]
      change ((traceAt l.actualEntry s).map observedEvent).length ≤ _
      rw [List.length_map, len]
      exact Nat.le_refl _
  · intro l s trace t l' s' trace' t' h h' run run' same
    change key (os := os) l s = key (os := os) l' s' at same
    exact (observedFacts os l s t trace h run).1.trans
      ((congrArg observedTrace same).trans (observedFacts os l' s' t' trace' h' run').1.symm)
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2
  · intro l s trace t _ run
    obtain ⟨_, _, rfl, _, _⟩ := run
    change (List.filterMap _ (List.map observedEvent _)) = []
    rw [List.filterMap_map]
    apply List.filterMap_eq_nil_iff.mpr
    intro event _
    rfl

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Equal.ARM64
