import Expected.QuicCidIsRISCV64Baseline
import Proofs.QuicCidIsRISCV64Call
import Proofs.QuicCidIsBaseline
import Proofs.QuicCidIsReference

noncomputable section
namespace Quic.CidIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline hiding Address
open Quic.Put24.Contract (Load)
open Quic.Equal (address)
open Equal.RISCV64 (PlatformState view word samePlatform fetchWidth fetchWidthFit)
open Quic.Equal.Registered (InsideAccess region within permitsBase)
set_option maxHeartbeats 2600000

private def nativeStep (s : RAMMachine) : Option (Event × RAMMachine) := do
  let pc ← s.regs.get? .PC
  let (width, inst) ← match Equal.RISCV64.fetchDecode.run s with
    | .ok decoded _ => decoded
    | .error _ _ => none
  let e ← Equal.RISCV64.observe pc width inst s
  match Equal.RISCV64.fetchedStep.run s with
  | .ok true t => some (e,t)
  | _ => none

private theorem seenPC {pc width inst s e} (seen : Equal.RISCV64.observe pc width inst s = some e) :
    e.pc = pc := by
  unfold Equal.RISCV64.observe at seen
  split at seen
  · simp only [Option.map_eq_some_iff] at seen
    obtain ⟨_, _, rfl⟩ := seen
    rfl
  · split at seen
    · simp only [Option.map_eq_some_iff] at seen
      obtain ⟨_, _, rfl⟩ := seen
      rfl
    · contradiction
  · exact (congrArg Equal.Registered.Event.pc (Option.some.inj seen)).symm

private theorem stepPC (s : RAMMachine) (e : Event) (t : RAMMachine)
    (h : nativeStep s = some (e,t)) : e.pc = (s.regs.get? .PC).getD 0 := by
  unfold nativeStep at h
  cases atPC : s.regs.get? .PC with
  | none => simp [atPC] at h
  | some pc =>
    simp only [atPC, Option.getD_some] at h ⊢
    split at h
    next decoded _ _ =>
      cases decoded with
      | none => simp at h
      | some pair =>
        obtain ⟨width, inst⟩ := pair
        cases seen : Equal.RISCV64.observe pc width inst s with
        | none => simp [seen] at h
        | some original =>
          split at h <;> simp_all [Bind.bind, Option.bind]
          exact seenPC seen
    next => simp at h

private theorem ownSeen (i : Site) (pc : Address) (s : RAMMachine) :
    Equal.RISCV64.observe pc 4 i.instr s = observe i pc s := by
  have width : fetchWidth pc 4 = 4 := by unfold fetchWidth; split <;> rfl
  cases i <;> simp [observe, Equal.RISCV64.observe, Site.instr, reg, width,
    sign_extend, Sail.BitVec.signExtend, BitVec.signExtend]

private theorem ownChain {s t trace} (h : OwnExecutes s trace t) :
    Registered.Chain nativeStep s trace t := by
  induction h with
  | stop => exact .stop _
  | next atPC decoded seen run _ ih =>
    apply Quic.BytesIs.Registered.Chain.next _ ih
    simp [nativeStep, atPC, decoded, ownSeen, seen, run]

private theorem calleeChain {s t trace} (h : Equal.RISCV64.Executes s trace t) :
    Registered.Chain nativeStep s trace t := by
  induction h with
  | stop => exact .stop _
  | next atPC decoded seen run _ ih =>
    apply Quic.BytesIs.Registered.Chain.next _ ih
    simp [nativeStep, atPC, decoded, seen, run]

private theorem invocationChain {callee s t trace} (h : Invocation callee s trace t) :
    Registered.Chain nativeStep s trace t := by
  cases h with
  | direct run => exact ownChain run
  | tail pre _ post => exact (ownChain pre).append (calleeChain post)

private abbrev ReadSafe (k : Registered.Public) (r : Option (Address × Nat)) : Prop :=
  ∀ a w, r = some (a,w) → ∃ r ∈ Registered.inputs .linuxRV k, InsideAccess r a w

private abbrev WriteSafe (k : Registered.Public) (w : Option (Address × Nat)) : Prop :=
  ∀ a n, w = some (a,n) → InsideAccess (Registered.output k) a n

private theorem readN (k : Registered.Public) : ReadSafe k (some (k.n, 8)) := by
  intro a w eq
  cases eq
  exact ⟨_, by simp [Registered.inputs], permitsBase _ _⟩

private theorem readM (k : Registered.Public) : ReadSafe k (some (k.m, 8)) := by
  intro a w eq
  cases eq
  refine ⟨region k.m 32, by simp [Registered.inputs], ?_⟩
  exact ⟨by simp [region], by simp [region]⟩

private theorem writeOutput (k : Registered.Public) : WriteSafe k (some (k.output, 8)) := by
  intro a w eq
  cases eq
  exact permitsBase _ _

private theorem noRead (k : Registered.Public) : ReadSafe k none := by intro _ _ eq; cases eq
private theorem noWrite (k : Registered.Public) : WriteSafe k none := by intro _ _ eq; cases eq

private theorem readSrc (k : Registered.Public) {loans} (held : Registered.Leases .linuxRV k loans)
    (base : Address) (count : Nat) (reg : region base count ∈ Registered.inputs .linuxRV k)
    (i : Nat) (inside : i < count) : ReadSafe k (some (address base i, 1)) := by
  intro a w eq
  cases eq
  exact ⟨_, reg, within _ _ _ _ (held.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ reg))) inside (by omega)⟩

private theorem safeSite (k : Registered.Public) {loans} (held : Registered.Leases .linuxRV k loans)
    (alignment : k.callee.toNat % 4 = 0) (i w : Nat)
    (inside : i < 44) (positive : 0 < w) (width : i+w ≤ 44) (fetch : i+4 ≤ 44 ∨ i % 4 ≠ 0)
    (rwr : ReadSafe k r) (wwr : WriteSafe k w' ) :
    Registered.SafeEvent .linuxRV k (Equal.RISCV64.atOffset k.callee i w r w') := by
  have fit := fetchWidthFit k.callee i w alignment width fetch
  have valid : (region k.callee 44).Valid :=
    held.valid (Registered.calleeCode .linuxRV k) (by simp [Registered.borrowed])
  refine ⟨?_, Or.inr ?_, rwr, wwr⟩
  · change 0 < fetchWidth (address k.callee i) w
    unfold fetchWidth
    split <;> omega
  · change InsideAccess (region k.callee 44) (address k.callee i) (fetchWidth (address k.callee i) w)
    exact within _ _ _ _ valid inside fit

private theorem addresses (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem safeLoop (k : Registered.Public) {loans} (held : Registered.Leases .linuxRV k loans)
    (aligned : k.callee.toNat % 4 = 0) (i n : Nat) (fit : i+n ≤ k.readCount) (fit' : i+n ≤ k.readCount) :
    ∀ e ∈ Equal.RISCV64.loopTrace k.callee (address k.p i) (address k.q i) k.output n, Registered.SafeEvent .linuxRV k e := by
  induction n generalizing i with
  | zero =>
    intro e hm
    simp only [Equal.RISCV64.loopTrace, Equal.RISCV64.conclusion, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (by decide) (noRead k) (noWrite k)
            | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (by decide) (noRead k) (writeOutput k)
  | succ n ih =>
    intro e hm
    rw [Equal.RISCV64.loopTrace, List.mem_append] at hm
    rcases hm with head | tail
    · have first := readSrc k held k.p k.readCount (by simp [Registered.inputs]) i (by omega)
      have second := readSrc k held k.q k.readCount (by simp [Registered.inputs]) i (by omega)
      simp only [Equal.RISCV64.iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (by decide) (noRead k) (noWrite k)
              | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (by decide) first (noWrite k)
              | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (by decide) second (noWrite k)
    · rw [addresses, addresses] at tail
      exact ih (i+1) (by omega) (by omega) e tail

private theorem traceSafe (k : Registered.Public) {loans} (held : Registered.Leases .linuxRV k loans) (alignment : k.callee.toNat % 4 = 0) (compare : k.compares) :
    ∀ e ∈ Equal.RISCV64.traceAt k.calleeKey, Registered.SafeEvent .linuxRV k e := by
  intro e hm
  change e ∈ Equal.RISCV64.atOffset k.callee 0 2 (some (k.n, 8)) :: Equal.RISCV64.atOffset k.callee 2 2 ::
    Equal.RISCV64.loopTrace k.callee k.p k.q k.output k.count at hm
  rcases List.mem_cons.mp hm with rfl | rest
  · exact safeSite k held alignment 0 2 (by decide) (by decide) (by decide) (by decide) (readN k) (noWrite k)
  · rcases List.mem_cons.mp rest with rfl | tail
    · exact safeSite k held alignment 2 2 (by decide) (by decide) (by decide) (by decide) (noRead k) (noWrite k)
    · have fits : 0 + k.count ≤ k.readCount := by simp [Registered.Public.readCount, compare]
      exact safeLoop k held alignment 0 k.count fits fits e (by simpa [address] using tail)

private theorem safeOwn (k : Registered.Public) {external} (lease : Registered.Leases .linuxRV k external)
    (i : Site) (r w : Option (Address × Nat)) (read : ReadSafe k r) (write : WriteSafe k w) :
    Registered.SafeEvent .linuxRV k (ownEvent k.entry i r w) := by
  have valid : (region k.entry 48).Valid :=
    lease.valid (Registered.ownCode .linuxRV k) (by simp [Registered.borrowed])
  have fit : i.off + 4 ≤ 48 := by cases i <;> decide
  refine ⟨by change 0 < 4; decide, Or.inl ?_, read, write⟩
  change InsideAccess (region k.entry 48) (address k.entry i.off) 4
  exact within _ _ _ _ valid (by omega) fit

private theorem safeTrace (l : Load .linuxRV) (s : PlatformState)
    (h : BaselineEntry l s) (e : Event) (present : e ∈ publicTrace (nativeKey l s) s.mapping) :
    Registered.SafeEvent .linuxRV (key l s) e := by
  obtain ⟨external, held⟩ := h.loans
  let k := key l s
  let a := nativeKey l s
  change e ∈ publicTrace a s.mapping at present
  unfold publicTrace at present
  rcases List.mem_append.mp present with before | body
  · rcases List.mem_append.mp before with head | bound
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl
      · exact safeOwn k held .readN _ _ (readN k) (noWrite k)
      · exact safeOwn k held .readM _ _ (readM k) (noWrite k)
      · exact safeOwn k held .compare _ _ (noRead k) (noWrite k)
    · by_cases same : mappedBytes s.mapping a.n 8 = mappedBytes s.mapping a.m 8
      · simp only [boundTrace, if_pos same, List.mem_cons, List.not_mem_nil, or_false] at bound
        rcases bound with rfl | rfl
        · exact safeOwn k held .limit _ _ (noRead k) (noWrite k)
        · exact safeOwn k held .guard _ _ (noRead k) (noWrite k)
      · simp [boundTrace, same] at bound
  · by_cases compare : compares a s.mapping
    · rw [if_pos compare] at body
      rcases List.mem_append.mp body with args | called
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at args
        rcases args with rfl | rfl | rfl | rfl <;>
          exact safeOwn k held _ _ _ (noRead k) (noWrite k)
      · exact traceSafe k held (h.admitted.equalGrant compare).entryEven
          ⟨congrArg BitVec.toNat compare.1, compare.2⟩ e called
    · rw [if_neg compare] at body
      simp only [List.mem_cons, List.not_mem_nil, or_false] at body
      rcases body with rfl | rfl | rfl
      · exact safeOwn k held .store _ _ (noRead k) (writeOutput k)
      · exact safeOwn k held .status _ _ (noRead k) (noWrite k)
      · exact safeOwn k held .finish _ _ (noRead k) (noWrite k)

private theorem resultAgreement (l : Load .linuxRV) (s : PlatformState) (h : BaselineEntry l s) :
    (reference s.mapping.byteAt (key l s).p (key l s).m (key l s).count (key l s).extent).2 = resultValue l s := by
  let k := key l s
  change (reference s.mapping.byteAt k.p k.m k.count k.extent).2 =
    (reference (view s) k.p k.m k.count k.extent).2
  by_cases compare : k.compares
  · have virtual : ∀ i, i < k.count → view s (address k.p i) = s.mapping.byteAt (address k.p i) :=
      fun i hi => h.inputs (region k.p k.readCount) (by simp [Registered.inputs, k]) i
        (by simpa [Registered.Public.readCount, compare] using hi)
    have virtual' : ∀ i, i < k.count → view s (address k.q i) = s.mapping.byteAt (address k.q i) :=
      fun i hi => h.inputs (region k.q k.readCount) (by simp [Registered.inputs, k]) i
        (by simpa [Registered.Public.readCount, compare] using hi)
    have matched : Equal.matched s.mapping.byteAt k.p k.q k.count ↔ Equal.matched (view s) k.p k.q k.count := by
      unfold Equal.matched
      constructor <;> intro equal i hi
      · rw [virtual i hi, virtual' i hi]
        exact equal i hi
      · have reads := equal i hi
        rwa [virtual i hi, virtual' i hi] at reads
    rw [referenceCompare compare.1 compare.2, referenceCompare compare.1 compare.2]
    have left := Equal.referenceCorrect s.mapping.byteAt k.p k.q k.count
    have right := Equal.referenceCorrect (view s) k.p k.q k.count
    change (Equal.reference s.mapping.byteAt k.p k.q k.count).2 =
      (Equal.reference (view s) k.p k.q k.count).2
    by_cases hg : Equal.matched s.mapping.byteAt k.p k.q k.count
    · exact (left.2.1.mpr hg).trans (right.2.1.mpr (matched.mp hg)).symm
    · exact (left.2.2.mpr hg).trans (right.2.2.mpr fun pos => hg (matched.mpr pos)).symm
  · rw [referenceMismatch compare, referenceMismatch compare]

private def publicSchedule (k : Registered.Public) : List Event :=
  ([ownEvent k.entry .readN (some (k.n, 8)), ownEvent k.entry .readM (some (k.m, 8)),
    ownEvent k.entry .compare] ++
    (if k.count = k.extent then [ownEvent k.entry .limit, ownEvent k.entry .guard] else [])) ++
  if k.compares then
    ([.saveN, .moveQ, .moveN, .tail].map fun i => ownEvent k.entry i) ++
    Equal.RISCV64.traceAt k.calleeKey
  else [ownEvent k.entry .store none (some (k.output, 8)), ownEvent k.entry .status, ownEvent k.entry .finish]

private theorem schedule (l : Load .linuxRV) (s : PlatformState) :
    publicTrace (nativeKey l s) s.mapping = publicSchedule (key l s) := by
  have same : (mappedBytes s.mapping (nativeKey l s).n 8 = mappedBytes s.mapping (nativeKey l s).m 8) ↔
      (key l s).count = (key l s).extent := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have comparing : compares (nativeKey l s) s.mapping ↔ (key l s).compares := by
    unfold compares Registered.Public.compares
    exact and_congr same Iff.rfl
  unfold publicTrace publicSchedule boundTrace
  by_cases eq : (key l s).count = (key l s).extent
  · rw [if_pos (same.mpr eq), if_pos eq]
    by_cases cmp : (key l s).compares
    · simp only [if_pos (comparing.mpr cmp), if_pos cmp]
      rfl
    · simp only [if_neg (fun h => cmp (comparing.mp h)), if_neg cmp]
      rfl
  · have cmp : ¬ (key l s).compares := fun h => eq h.1
    rw [if_neg (fun h => eq (same.mp h)), if_neg eq]
    simp only [if_neg (fun h => cmp (comparing.mp h)), if_neg cmp]
    rfl

private theorem bytesOut (l : Load .linuxRV) (s t : PlatformState) (h : BaselineEntry l s)
    (placement : t.physical = s.physical) (value : Address)
    (mem : t.cpu.mem = (patchWord s.cpu (s.physical (key l s).output) value).mem)
    (i : Nat) (hi : i < 8) :
    view t (address (key l s).output i) = value.extractLsb' (8 * i) 8 := by
  unfold view
  rw [placement, h.placement i hi, mem]
  change ((patchWord s.cpu (s.physical (key l s).output) value).mem[
    (s.physical (key l s).output + BitVec.ofNat 64 i).toNat]?).getD 0 = _
  rw [patchWord_byte _ _ _ _ hi, Option.getD_some, BitVec.setWidth_ushiftRight_eq_extractLsb]

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]


private theorem wordOut (l : Load .linuxRV) (s t : PlatformState) (h : BaselineEntry l s)
    (placement : t.physical = s.physical) (value : Address)
    (mem : t.cpu.mem = (patchWord s.cpu (s.physical (key l s).output) value).mem) :
    word t (key l s).output = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have byteFits : i / 8 < 8 := by omega
  have bitFits : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have splitIndex : 8*(i / 8) + i % 8 = i := by omega
  change (mappedBytes {t.mapping with byteAt := view t} (key l s).output 8).getLsbD i = _
  rw [← splitIndex]
  rw [mapped_word_bit _ _ 8 _ _ byteFits bitFits]
  change (view t (address (key l s).output (i / 8))).getLsbD (i % 8) = _
  rw [bytesOut l s t h placement value mem _ byteFits, BitVec.getLsbD_extractLsb']
  simp [bitFits]

private theorem facts (l : Load .linuxRV) (s : PlatformState) (h : BaselineEntry l s) :
    ∃ t, observes l s (publicTrace (nativeKey l s) s.mapping) t ∧
      t.cpu.regs.get? .x10 = some 0 ∧ ControlsAgree s.cpu t.cpu ∧ Equal.RISCV64.sameAux s.cpu t.cpu ∧
      visibleMemory l s t ∧ (publicTrace (nativeKey l s) s.mapping).length ≤ 9 * (key l s).count + 19 ∧
      transfer (nativeKey l s) s.mapping s.physical s.footprint s.cpu (publicTrace (nativeKey l s) s.mapping) t.cpu := by
  obtain ⟨u, ran, ret, status, frame, aux, mem, len, calls⟩ :=
    checkedTransfer l (nativeKey l s) s.mapping s.physical s.footprint s.cpu h.admitted
  let t : PlatformState := {s with cpu := u}
  refine ⟨t, ⟨ran, ret, ⟨rfl, rfl, rfl⟩, ?_⟩, status, frame, aux, ?_, len, calls⟩
  · obtain ⟨_, held⟩ := h.loans
    intro e he
    exact (safeTrace l s h e he).noResume held
  · unfold visibleMemory
    exact mem.trans (congrArg (fun x => (patchWord s.cpu (s.physical (key l s).output) x).mem)
      (resultAgreement l s h))

private theorem observedFacts (l : Load .linuxRV) (s t : PlatformState) (trace : List Event)
    (h : BaselineEntry l s) (run : observes l s trace t) :
    trace = publicTrace (nativeKey l s) s.mapping ∧ t.cpu.regs.get? .PC = some (key l s).resume ∧
      t.cpu.regs.get? .x10 = some 0 ∧ ControlsAgree s.cpu t.cpu ∧ Equal.RISCV64.sameAux s.cpu t.cpu ∧
      samePlatform s t ∧ visibleMemory l s t ∧ trace.length ≤ 9 * (key l s).count + 19 ∧
      transfer (nativeKey l s) s.mapping s.physical s.footprint s.cpu trace t.cpu := by
  obtain ⟨out, ⟨first, ret, platform, apart⟩, status, frame, aux, mem, len, calls⟩ := facts l s h
  obtain ⟨second, ret', platform', apart'⟩ := run
  let pc := fun m : RAMMachine => (m.regs.get? .PC).getD 0
  have finish : pc out.cpu = (key l s).resume := by simp [pc, ret]
  have finish' : pc t.cpu = (key l s).resume := by simp [pc, ret']
  obtain ⟨same, cpuEq⟩ := Quic.BytesIs.Registered.Chain.completedUnique pc stepPC
    (invocationChain second) (invocationChain first) finish' finish apart' apart
  have outEq : out = t := by
    obtain ⟨mapping, physical, footprint⟩ := platform
    obtain ⟨mapping', physical', footprint'⟩ := platform'
    cases out
    cases t
    cases cpuEq
    cases mapping.trans mapping'.symm
    cases physical.trans physical'.symm
    cases footprint.trans footprint'.symm
    rfl
  subst out
  rw [same]
  exact ⟨rfl, ret', status, frame, aux, platform', mem, len, calls⟩

theorem linux_equal : LinuxEqual := by
  apply Registered.completed
  · intro l s trace t h run
    have status := (observedFacts l s t trace h run).2.2.1
    change (t.cpu.regs.get? .x10).getD 1 = 0
    simp [status]
  · intro l s trace t h run
    obtain ⟨_, _, _, _, _, platform, mem, _, _⟩ := observedFacts l s t trace h run
    exact wordOut l s t h platform.2.1 _ mem
  · intro l s trace t h run e present
    change e ∈ trace at present
    rw [(observedFacts l s t trace h run).1] at present
    exact safeTrace l s h e present
  · intro l s h
    exact h.loans
  · intro l s trace t h run
    obtain ⟨_, ret, _, frame, aux, platform, mem, _, _⟩ := observedFacts l s t trace h run
    constructor
    · intro a apart
      change view t a = view s a
      unfold view
      rw [platform.2.1, visibleMemory] at *
      rw [mem, patchWord_outside _ _ _ _ (h.outside a apart)]
    · exact ⟨ret, frame, aux, platform⟩
  · constructor
    · intro l s h
      obtain ⟨t, ran, _⟩ := facts l s h
      exact ⟨_, t, ran⟩
    · intro l s trace t h run
      exact (observedFacts l s t trace h run).2.2.2.2.2.2.2.1
  · intro l s trace t l' s' trace' t' h h' run run' same
    exact (observedFacts l s t trace h run).1.trans ((schedule l s).trans
      ((congrArg publicSchedule same).trans
        ((schedule l' s').symm.trans (observedFacts l' s' t' trace' h' run').1.symm)))
  · intro l s trace t h run
    exact (observedFacts l s t trace h run).2.2.2.2.2.2.1
  · intro l s trace t h run
    change List.filterMap _ trace = []
    rw [(observedFacts l s t trace h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    exact if_pos (safeTrace l s h e he).1
  · intro l s trace t h run
    exact (observedFacts l s t trace h run).2.2.2.2.2.2.2.2
  · exact fun _ _ => rfl

/-- A nested caller can use the registered trace and the precise memory
    update without choosing any particular final machine state. -/
theorem callerFacts (l : Load .linuxRV) (s : PlatformState) (h : BaselineEntry l s) :
    ∃ t, observes l s (publicTrace (nativeKey l s) s.mapping) t ∧
      t.cpu.regs.get? .x10 = some 0 ∧ ControlsAgree s.cpu t.cpu ∧ Equal.RISCV64.sameAux s.cpu t.cpu ∧
      visibleMemory l s t ∧ (publicTrace (nativeKey l s) s.mapping).length ≤ 9 * (key l s).count + 19 ∧
      transfer (nativeKey l s) s.mapping s.physical s.footprint s.cpu (publicTrace (nativeKey l s) s.mapping) t.cpu := facts l s h

theorem callerTrace {l l' : Load .linuxRV} {s s' : PlatformState}
    (h : key l s = key l' s') :
    publicTrace (nativeKey l s) s.mapping = publicTrace (nativeKey l' s') s'.mapping := by
  rw [schedule,schedule,h]

theorem callerUnique {l : Load .linuxRV} {s t u : PlatformState} {xs ys : List Event}
    (first : observes l s xs t) (second : observes l s ys u) : t.cpu = u.cpu := by
  let pc := fun m : RAMMachine => (m.regs.get? .PC).getD 0
  have ret : pc t.cpu = (key l s).resume := by simp [pc, first.2.1]
  have ret' : pc u.cpu = (key l s).resume := by simp [pc, second.2.1]
  exact (Quic.BytesIs.Registered.Chain.completedUnique pc stepPC
    (invocationChain first.1) (invocationChain second.1) ret ret' first.2.2.2 second.2.2.2).2

end Quic.CidIs.RISCV64
