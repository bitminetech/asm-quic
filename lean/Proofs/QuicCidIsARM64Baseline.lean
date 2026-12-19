import Expected.QuicCidIsARM64Baseline
import Proofs.QuicCidIsARM64Call
import Proofs.QuicCidIsBaseline

namespace Quic.CidIs.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal (address)
open Quic.Equal.Registered (InsideAccess region within permitsBase)
set_option maxHeartbeats 3000000

private def nativeStep (s : State) : Option (Equal.Registered.Event × State) :=
  if s.status = .Running then
    ((Program.ofWords 0 []).fetchMem s.mem s.pc).map fun i =>
      (liftEvent (Equal.ARM64.observation i s), (Program.ofWords 0 []).evalInst i s)
  else none

private theorem stepPC (s : State) (e : Equal.Registered.Event) (t : State)
    (h : nativeStep s = some (e,t)) : e.pc = s.pc := by
  unfold nativeStep at h
  split at h
  · generalize (Program.ofWords 0 []).fetchMem s.mem s.pc = fetched at h
    cases fetched with
    | none => simp at h
    | some i =>
      cases Option.some.inj h
      cases i <;> rfl
  · contradiction

private theorem ownChain {base jump s t trace} (h : Executes base jump trace s t) :
    Registered.Chain nativeStep s (trace.map liftEvent) t := by
  induction h with
  | stop => exact .stop _
  | next live fetched _ ih =>
    apply Quic.BytesIs.Registered.Chain.next _ ih
    unfold nativeStep
    rw [if_pos live]
    change (program _ _).fetchMem _ _ = _ at fetched
    erw [fetched]
    rfl

private theorem calleeChain {base s t trace} (h : Equal.ARM64.Executes base trace s t) :
    Registered.Chain nativeStep s (trace.map liftEvent) t := by
  induction h with
  | stop => exact .stop _
  | next live fetched _ ih =>
    apply Quic.BytesIs.Registered.Chain.next _ ih
    unfold nativeStep
    rw [if_pos live]
    erw [fetched]
    rfl

private theorem invocationChain {base dest s t trace} (h : Invocation base dest trace s t) :
    Registered.Chain nativeStep s (trace.map liftEvent) t := by
  cases h with
  | direct run => exact ownChain run
  | tail pre _ post => rw [List.map_append]; exact (ownChain pre).append (calleeChain post)

private abbrev ReadSafe (p : Profile) (k : Registered.Public) (r : Option (Address × Nat)) : Prop :=
  ∀ a w, r = some (a,w) → ∃ r ∈ Registered.inputs p k, InsideAccess r a w

private abbrev WriteSafe (k : Registered.Public) (w : Option (Address × Nat)) : Prop :=
  ∀ a n, w = some (a,n) → InsideAccess (Registered.output k) a n

private theorem readN (p : Profile) (k : Registered.Public) : ReadSafe p k (some (k.n, 8)) := by
  intro a w eq
  cases eq
  exact ⟨_, by simp [Registered.inputs], permitsBase _ _⟩

private theorem readM (p : Profile) (k : Registered.Public) : ReadSafe p k (some (k.m, 8)) := by
  intro a w eq
  cases eq
  refine ⟨region k.m 32, by simp [Registered.inputs], ?_⟩
  exact ⟨by simp [region], by simp [region]⟩

private theorem writeOutput (k : Registered.Public) : WriteSafe k (some (k.output, 8)) := by
  intro a w eq
  cases eq
  exact permitsBase _ _

private theorem safeOwn (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (i : Nat) (fits : i < 13)
    (r w : Option (Address × Nat)) (read : ReadSafe os.profile k r) (write : WriteSafe k w) :
    Registered.SafeEvent os.profile k (liftEvent (site k.entry i, r, w)) := by
  have size : Registered.textSize os.profile = 52 := by cases os <;> rfl
  have valid := lease.valid (Registered.ownCode os.profile k) (by simp [Registered.borrowed])
  change (region k.entry (Registered.textSize os.profile)).Valid at valid
  rw [size] at valid
  refine ⟨by change 0 < 4; decide, Or.inl ?_, read, write⟩
  change InsideAccess (region k.entry (Registered.textSize os.profile)) (address k.entry (4*i)) 4
  rw [size]
  exact within _ _ _ _ valid (by omega) (by omega)

private theorem safeTail (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (i : Nat) (fits : i < 17)
    (r w : Option (Address × Nat)) (read : ReadSafe os.profile k r) (write : WriteSafe k w) :
    Registered.SafeEvent os.profile k (liftEvent (Equal.ARM64.site k.callee i, r, w)) := by
  have size : Quic.Equal.Registered.activeBytes os.profile = 68 := by cases os <;> rfl
  have valid := lease.valid (Registered.calleeCode os.profile k) (by simp [Registered.borrowed])
  change (region k.callee (Quic.Equal.Registered.activeBytes os.profile)).Valid at valid
  rw [size] at valid
  refine ⟨by change 0 < 4; decide, Or.inr ?_, read, write⟩
  change InsideAccess (region k.callee (Quic.Equal.Registered.activeBytes os.profile)) (address k.callee (4*i)) 4
  rw [size]
  exact within _ _ _ _ valid (by omega) (by omega)

private theorem addresses (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i + 1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem safeLoop (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (start n : Nat)
    (first : start + n ≤ k.readCount) (second : start + n ≤ k.readCount) :
    ∀ e ∈ Equal.ARM64.loopTrace k.callee (address k.p start) (address k.q start) k.output n,
      Registered.SafeEvent os.profile k (liftEvent e) := by
  induction n generalizing start with
  | zero =>
    intro e mem
    simp only [Equal.ARM64.loopTrace, Equal.ARM64.conclusion, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeTail os k lease _ (by decide) _ _ (by intro _ _ eq; cases eq) (writeOutput k)
            | exact safeTail os k lease _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
  | succ n ih =>
    intro e mem
    rw [Equal.ARM64.loopTrace, List.mem_append] at mem
    rcases mem with head | tail
    · have readFirst : ReadSafe os.profile k (some (address k.p start, 1)) := by
        intro a w eq
        cases eq
        have held : region k.p k.readCount ∈ Registered.inputs os.profile k := by simp [Registered.inputs]
        refine ⟨_, held, within _ _ _ _ ?_ (by omega) (by omega)⟩
        exact lease.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held))
      have readSecond : ReadSafe os.profile k (some (address k.q start, 1)) := by
        intro a w eq
        cases eq
        have held : region k.q k.readCount ∈ Registered.inputs os.profile k := by simp [Registered.inputs]
        refine ⟨_, held, within _ _ _ _ ?_ (by omega) (by omega)⟩
        exact lease.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held))
      simp only [Equal.ARM64.iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeTail os k lease _ (by decide) _ _ readFirst (by intro _ _ eq; cases eq)
              | exact safeTail os k lease _ (by decide) _ _ readSecond (by intro _ _ eq; cases eq)
              | exact safeTail os k lease _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
    · rw [addresses, addresses] at tail
      exact ih (start + 1) (by omega) (by omega) e tail

private theorem safeTrace (os : OS) (load : Load os.profile) (s : State)
    (h : BaselineEntry os load s) (e : Event)
    (present : e ∈ publicTrace load.actualEntry (destination load) s) :
    Registered.SafeEvent os.profile (key (os := os) load s) (liftEvent e) := by
  obtain ⟨external, lease⟩ := h.loans
  let k := key (os := os) load s
  change Registered.SafeEvent os.profile k (liftEvent e)
  unfold publicTrace at present
  rcases List.mem_append.mp present with before | rest
  · rcases List.mem_append.mp before with head | bound
    · simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl
      · have safe := safeOwn os k lease 0 (by decide) (some (k.n, 8)) none
          (readN os.profile k) (by intro _ _ eq; cases eq)
        simpa [k, key, site] using safe
      · exact safeOwn os k lease 1 (by decide) _ _ (readM os.profile k) (by intro _ _ eq; cases eq)
      · exact safeOwn os k lease 2 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
      · exact safeOwn os k lease 3 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
    · by_cases same : count s = extent s
      · simp only [boundTrace, if_pos same, List.mem_cons, List.not_mem_nil, or_false] at bound
        rcases bound with rfl | rfl <;>
          exact safeOwn os k lease _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
      · simp [boundTrace, same] at bound
  · by_cases compare : compares s
    · rw [if_pos compare] at rest
      rcases List.mem_append.mp rest with args | called
      · simp only [takeTailTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at args
        rcases args with rfl | rfl | rfl | rfl <;>
          exact safeOwn os k lease _ (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at called
        rcases called with rfl | rfl | loop
        · have safe := safeTail os k lease 0 (by decide) (some (k.n, 8)) none
            (readN os.profile k) (by intro _ _ eq; cases eq)
          simpa [k, key, Equal.ARM64.site, address] using safe
        · exact safeTail os k lease 1 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
        · have allowed : k.compares := ⟨congrArg BitVec.toNat compare.1, compare.2⟩
          have seek : e ∈ Equal.ARM64.loopTrace k.callee (address k.p 0) (address k.q 0) k.output k.count := by
            simpa [address, k, key] using loop
          have accessible : 0 + k.count ≤ k.readCount := by simp [Registered.Public.readCount, allowed]
          exact safeLoop os k lease 0 k.count accessible accessible e seek
    · rw [if_neg compare] at rest
      simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl | rfl
      · exact safeOwn os k lease 10 (by decide) _ _ (by intro _ _ eq; cases eq) (writeOutput k)
      · exact safeOwn os k lease 11 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)
      · exact safeOwn os k lease 12 (by decide) _ _ (by intro _ _ eq; cases eq) (by intro _ _ eq; cases eq)

private theorem facts (os : OS) (load : Load os.profile) (s : State) (h : BaselineEntry os load s) :
    ∃ t, observes (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t ∧
      t.status = .Running ∧ t.readReg64 .x0 = 0 ∧ visibleMemory s t ∧ Equal.ARM64.Frame s t ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 7 * (count s).toNat + 21 ∧
      transfer (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t := by
  obtain ⟨t, run, pc, live, status, mem, frame, length, calls⟩ := checkedTransfer os load s h.toAdmitted
  refine ⟨t, ⟨_, run, rfl, pc, ?_⟩, live, status, mem, frame, length, calls⟩
  obtain ⟨_, lease⟩ := h.loans
  intro e present
  obtain ⟨a, here, rfl⟩ := List.mem_map.mp present
  exact (safeTrace os load s h a here).noResume lease

private theorem observedFacts (os : OS) (load : Load os.profile) (s t : State)
    (trace : List Equal.Registered.Event) (h : BaselineEntry os load s)
    (observed : observes (os := os) load s trace t) :
    trace = (publicTrace load.actualEntry (destination load) s).map liftEvent ∧
      t.pc = load.actualCall + 4 ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      visibleMemory s t ∧ Equal.ARM64.Frame s t ∧ trace.length ≤ 7 * (count s).toNat + 21 ∧
      transfer (os := os) load s trace t := by
  obtain ⟨u, ⟨head, first, heq, pc, apart⟩, live, status, mem, frame, length, calls⟩ := facts os load s h
  obtain ⟨seen, second, seq, rpc, apart'⟩ := observed
  rw [heq] at apart
  rw [seq] at apart'
  obtain ⟨same, rfl⟩ := Quic.BytesIs.Registered.Chain.completedUnique State.pc stepPC
    (invocationChain second) (invocationChain first) rpc pc apart' apart
  have eq := seq.trans (same.trans heq.symm)
  refine ⟨eq, rpc, live, status, mem, frame, ?_, ?_⟩
  · rwa [eq, List.length_map]
  · rwa [eq]

private theorem pairedTrace {os : OS} {load load' : Load os.profile} {s s' : State}
    (h : key (os := os) load s = key (os := os) load' s') :
    publicTrace load.actualEntry (destination load) s =
      publicTrace load'.actualEntry (destination load') s' := by
  have entry := congrArg Registered.Public.entry h
  have tail := congrArg Registered.Public.callee h
  have p := congrArg Registered.Public.p h
  have n := congrArg Registered.Public.n h
  have q := congrArg Registered.Public.q h
  have m := congrArg Registered.Public.m h
  have out := congrArg Registered.Public.output h
  have countEq := congrArg Registered.Public.count h
  have extentEq := congrArg Registered.Public.extent h
  change (count s).toNat = (count s').toNat at countEq
  change (extent s).toNat = (extent s').toNat at extentEq
  have cn := BitVec.eq_of_toNat_eq countEq
  have en := BitVec.eq_of_toNat_eq extentEq
  simp only [key] at entry tail p n q m out
  simp only [publicTrace, prefixTrace, boundTrace, compares, takeTailTrace, returnTrace,
    entry, tail, p, q, n, m, out, cn, en]

private theorem wordRoundtrip (m : Memory) (a x : Address) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem baseline (os : OS) : Equal (Registered.requirements (registered os)) := by
  apply Registered.completed
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.1
  · intro l s trace t h run
    have mem := (observedFacts os l s t trace h run).2.2.2.2.1
    change t.mem.read64 (s.readReg64 .x3) = _
    rw [visibleMemory] at mem
    rw [mem]
    exact wordRoundtrip _ _ _
  · intro l s trace t h run e present
    change e ∈ trace at present
    rw [(observedFacts os l s t trace h run).1] at present
    obtain ⟨native, here, rfl⟩ := List.mem_map.mp present
    exact safeTrace os l s h native here
  · intro l s h
    exact h.loans
  · intro l s trace t h run
    obtain ⟨_, ret, live, _, mem, frame, _, _⟩ := observedFacts os l s t trace h run
    constructor
    · intro a apart
      change t.mem.read8 a = _
      rw [visibleMemory] at mem
      rw [mem]
      have h0 := apart 0 (by decide)
      have h1 := apart 1 (by decide)
      have h2 := apart 2 (by decide)
      have h3 := apart 3 (by decide)
      have h4 := apart 4 (by decide)
      have h5 := apart 5 (by decide)
      have h6 := apart 6 (by decide)
      have h7 := apart 7 (by decide)
      simp [address] at h0 h1 h2 h3 h4 h5 h6 h7
      simp [Memory.read8, Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]
    · have stack := congrArg State.sp frame.2
      exact ⟨ret, live, stack, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := facts os l s h
      exact ⟨_, t, run⟩
    · intro l s trace t h run
      exact (observedFacts os l s t trace h run).2.2.2.2.2.2.1
  · intro l s trace t l' s' trace' t' h h' run run' same
    exact (observedFacts os l s t trace h run).1.trans
      ((congrArg (List.map liftEvent) (pairedTrace same)).trans (observedFacts os l' s' t' trace' h' run').1.symm)
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.1
  · intro l s trace t h run
    obtain ⟨_, _, rfl, _, _⟩ := run
    change List.filterMap _ (List.map liftEvent _) = []
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.2.2
  · exact fun _ _ => rfl

theorem linux_equal : LinuxEqual := baseline .linux
theorem windows_equal : WindowsEqual := baseline .windows
theorem macos_equal : MacosEqual := baseline .macos

/-- A nested caller can use the registered trace and the precise memory
    update without choosing any particular final machine state. -/
theorem callerFacts (os : OS) (load : Load os.profile) (s : State) (h : BaselineEntry os load s) :
    ∃ t, observes (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t ∧
      t.status = .Running ∧ t.readReg64 .x0 = 0 ∧ visibleMemory s t ∧ Equal.ARM64.Frame s t ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 7 * (count s).toNat + 21 ∧
      transfer (os := os) load s ((publicTrace load.actualEntry (destination load) s).map liftEvent) t := facts os load s h

theorem callerTrace {os : OS} {load load' : Load os.profile} {s s' : State}
    (h : key (os := os) load s = key (os := os) load' s') :
    publicTrace load.actualEntry (destination load) s =
      publicTrace load'.actualEntry (destination load') s' := pairedTrace h

theorem callerUnique {os : OS} {load : Load os.profile} {s t u : State}
    {xs ys : List Equal.Registered.Event} (first : observes (os := os) load s xs t)
    (second : observes (os := os) load s ys u) : t = u := by
  obtain ⟨_, run, rfl, ret, apart⟩ := first
  obtain ⟨_, run', rfl, ret', apart'⟩ := second
  exact (Quic.BytesIs.Registered.Chain.completedUnique State.pc stepPC
    (invocationChain run) (invocationChain run') ret ret' apart apart').2

end Quic.CidIs.ARM64
