import Expected.QuicEqualRISCV64Baseline
import Proofs.QuicEqualRISCV64Call
import Proofs.QuicEqualCall
import Proofs.QuicEqualBaseline

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Registered
open Quic.Baseline
open Quic.Put24.Contract (Load ExternalAction)
set_option maxHeartbeats 2600000

private abbrev ReadSafe (k : Public) (r : Option (Address × Nat)) : Prop :=
  ∀ a w, r = some (a,w) → ∃ r ∈ dataReads .linuxRV k, InsideAccess r a w

private abbrev WriteSafe (k : Public) (w : Option (Address × Nat)) : Prop :=
  ∀ a n, w = some (a,n) → InsideAccess (resultRegion k) a n

private theorem noRead (k : Public) : ReadSafe k none := by
  intro _ _ eq
  cases eq

private theorem noWrite (k : Public) : WriteSafe k none := by
  intro _ _ eq
  cases eq

private theorem readCount (k : Public) : ReadSafe k (some (k.countPointer, 8)) := by
  intro a w eq
  cases eq
  exact ⟨_, by simp [dataReads], permitsBase _ _⟩

private theorem writeResult (k : Public) : WriteSafe k (some (k.output, 8)) := by
  intro a w eq
  cases eq
  exact permitsBase _ _

private theorem readSrc (k : Public) {loans} (held : Leases .linuxRV k loans)
    (base : Address) (reg : region base k.count ∈ dataReads .linuxRV k)
    (i : Nat) (inside : i < k.count) : ReadSafe k (some (address base i, 1)) := by
  intro a w eq
  cases eq
  exact ⟨_, reg, within _ _ _ _ (held.readsValid _ reg) inside (by omega)⟩

private theorem addressOffset (base : Address) (i : Nat) (small : i < 44) :
    (address base i - base).toNat = i := by
  have cancel : address base i - base = BitVec.ofNat 64 i := by unfold address; bv_omega
  rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem safeSite (k : Public) {loans} (held : Leases .linuxRV k loans)
    (alignment : k.entry.toNat % 4 = 0) (i w : Nat)
    (inside : i < 44) (width : i+w ≤ 44) (fetch : i+4 ≤ 44 ∨ i % 4 ≠ 0)
    (rwr : ReadSafe k r) (wwr : WriteSafe k w' ) :
    SafeEvent .linuxRV k (atOffset k.entry i w r w') := by
  have fit := fetchWidthFit k.entry i w alignment width fetch
  have valid : (region k.entry 46).Valid := held.codeValid
  refine ⟨?_, rwr, wwr, ?_⟩
  · change InsideAccess (region k.entry 46) (address k.entry i) (fetchWidth (address k.entry i) w)
    exact within _ _ _ _ valid (by omega) (by omega)
  · change (address k.entry i - k.entry).toNat < 44
    rwa [addressOffset _ _ inside]

private theorem addresses (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem safeLoop (k : Public) {loans} (held : Leases .linuxRV k loans)
    (aligned : k.entry.toNat % 4 = 0) (i n : Nat) (fit : i+n ≤ k.count) :
    ∀ e ∈ loopTrace k.entry (address k.a i) (address k.b i) k.output n, SafeEvent .linuxRV k e := by
  induction n generalizing i with
  | zero =>
    intro e hm
    simp only [loopTrace, conclusion, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (noRead k) (noWrite k)
            | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (noRead k) (writeResult k)
  | succ n ih =>
    intro e hm
    rw [loopTrace, List.mem_append] at hm
    rcases hm with head | tail
    · have first := readSrc k held k.a (by simp [dataReads]) i (by omega)
      have second := readSrc k held k.b (by simp [dataReads]) i (by omega)
      simp only [iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) (noRead k) (noWrite k)
              | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) first (noWrite k)
              | exact safeSite k held aligned _ _ (by decide) (by decide) (by decide) second (noWrite k)
    · rw [addresses, addresses] at tail
      exact ih (i+1) (by omega) e tail

private theorem traceSafe (k : Public) {loans} (held : Leases .linuxRV k loans) (alignment : k.entry.toNat % 4 = 0) :
    ∀ e ∈ traceAt k, SafeEvent .linuxRV k e := by
  intro e hm
  change e ∈ atOffset k.entry 0 2 (some (k.countPointer, 8)) :: atOffset k.entry 2 2 ::
    loopTrace k.entry k.a k.b k.output k.count at hm
  rcases List.mem_cons.mp hm with rfl | rest
  · exact safeSite k held alignment 0 2 (by decide) (by decide) (by decide) (readCount k) (noWrite k)
  · rcases List.mem_cons.mp rest with rfl | tail
    · exact safeSite k held alignment 2 2 (by decide) (by decide) (by decide) (noRead k) (noWrite k)
    · exact safeLoop k held alignment 0 k.count (by omega) e (by simpa [address] using tail)

private theorem seenPC {pc width inst s e} (seen : observe pc width inst s = some e) : e.pc = pc := by
  unfold observe at seen
  split at seen
  · simp only [Option.map_eq_some_iff] at seen
    obtain ⟨_, _, rfl⟩ := seen
    rfl
  · split at seen
    · simp only [Option.map_eq_some_iff] at seen
      obtain ⟨_, _, rfl⟩ := seen
      rfl
    · contradiction
  · have eq := Option.some.inj seen
    exact (congrArg Registered.Event.pc eq).symm

private theorem wholeRun {s t u : RAMMachine} {events other : List Registered.Event} {resume : Address}
    (first : Executes s events t) (second : Executes s other u)
    (ret : t.regs.get? .PC = some resume) (ret' : u.regs.get? .PC = some resume)
    (apart : ∀ event ∈ events, event.pc ≠ resume) (apart' : ∀ event ∈ other, event.pc ≠ resume) :
    events = other ∧ t = u := by
  induction first generalizing other u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | next atPC _ seen _ _ =>
      exact (apart' _ (by simp) ((seenPC seen).trans (Option.some.inj (atPC.symm.trans ret)))).elim
  | next atPC decoded seen moved _ ih =>
    cases second with
    | stop =>
      exact (apart _ (by simp) ((seenPC seen).trans (Option.some.inj (atPC.symm.trans ret')))).elim
    | next atPC' decoded' seen' moved' tail =>
      cases Option.some.inj (atPC.symm.trans atPC')
      have sameOp := Option.some.inj (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      cases sameOp
      have sameEvent := Option.some.inj (seen.symm.trans seen')
      cases sameEvent
      have sameState := (EStateM.Result.ok.inj (moved.symm.trans moved')).2
      cases sameState
      obtain ⟨rfl, rfl⟩ := ih tail ret ret'
        (fun event hm => apart event (List.mem_cons_of_mem _ hm))
        (fun event hm => apart' event (List.mem_cons_of_mem _ hm))
      exact ⟨rfl, rfl⟩

private theorem spanView (l : Load .linuxRV) (s : PlatformState) (ready : Admitted l s)
    (base : Address) (mem : region base (key l s).count ∈ dataReads .linuxRV (key l s)) :
    span s.mapping.byteAt base (key l s).count = span (view s) base (key l s).count := by
  apply Vector.ext
  intro i inside
  rw [spanRead, spanRead]
  exact congrArg UInt8.ofBitVec (ready.inputs _ mem i inside).symm

private theorem executed (l : Load .linuxRV) (s : PlatformState) (h : Admitted l s) :
    ∃ out, Observes l s (traceAt (key l s)) out ∧
      (traceAt (key l s)).length = 9*(key l s).count + 10 ∧
      out.cpu.regs.get? .nextPC = some (key l s).resume ∧
      sameRegisters s.cpu out.cpu ∧ sameAux s.cpu out.cpu ∧ outputOnly l s out := by
  let k := key l s
  obtain ⟨out, ran, len, ret, next, status, b, count, acc, first, second, regs, aux, memory⟩ :=
    fetchedCall k s.mapping s.physical s.footprint s.cpu h.entry
  obtain ⟨loans, held⟩ := h.entry.grant.input
  have sameA := spanView l s h k.a (by simp [dataReads, k])
  have sameB := spanView l s h k.b (by simp [dataReads, k])
  change span s.mapping.byteAt k.a k.count = span (view s) k.a k.count at sameA
  change span s.mapping.byteAt k.b k.count = span (view s) k.b k.count at sameB
  have mem : out.mem = (patchWord s.cpu (s.physical k.output) (reference (view s) k.a k.b k.count).2).mem := by
    simpa only [reference, sameA, sameB] using memory
  refine ⟨{s with cpu := out}, ⟨ran, ret, ⟨rfl, rfl, rfl⟩, ?_⟩, len, next, regs, aux,
    status, b, count, acc, first, second, mem⟩
  intro event hm equal
  have inside := (traceSafe k held h.entry.grant.entryEven event hm).2.2.2
  rw [equal] at inside
  change (k.resume - k.entry).toNat < 44 at inside
  have outside : 44 ≤ (k.resume - k.entry).toNat := h.resumedOutside
  omega

private theorem observedFacts (l : Load .linuxRV) (s t : PlatformState) (trace : List Registered.Event)
    (h : Admitted l s) (run : Observes l s trace t) :
    trace = traceAt (key l s) ∧
      t.cpu.regs.get? .PC = some (key l s).resume ∧ t.cpu.regs.get? .nextPC = some (key l s).resume ∧
      sameRegisters s.cpu t.cpu ∧ sameAux s.cpu t.cpu ∧ samePlatform s t ∧ outputOnly l s t := by
  obtain ⟨out, ⟨first, ret, platform, apart⟩, _, next, regs, aux, only⟩ := executed l s h
  obtain ⟨second, ret', platform', apart'⟩ := run
  obtain ⟨same, cpuEq⟩ := wholeRun first second ret ret' apart apart'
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
  exact ⟨same.symm, ret', next, regs, aux, platform', only⟩

private theorem bytesOut (l : Load .linuxRV) (s t : PlatformState) (h : Admitted l s)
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


private theorem wordOut (l : Load .linuxRV) (s t : PlatformState) (h : Admitted l s)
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

private theorem positiveFetch (k : Public) : ∀ e ∈ traceAt k, 0 < e.fetch := by
  have atSite (base : Address) (i width : Nat) (r w : Option (Address × Nat)) (pos : 0 < width) :
      0 < (atOffset base i width r w).fetch := by
    change 0 < fetchWidth (address base i) width
    unfold fetchWidth
    split <;> omega
  have loopWidths : ∀ a b n, ∀ e ∈ loopTrace k.entry a b k.output n, 0 < e.fetch := by
    intro a b n
    induction n generalizing a b with
    | zero =>
      intro e h
      simp only [loopTrace, conclusion, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact atSite _ _ _ _ _ (by decide)
    | succ n ih =>
      intro e h
      rw [loopTrace, List.mem_append] at h
      rcases h with h | h
      · simp only [iteration, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact atSite _ _ _ _ _ (by decide)
      · exact ih _ _ e h
  intro e hm
  change e ∈ atOffset k.entry 0 2 (some (k.countPointer, 8)) :: atOffset k.entry 2 2 ::
    loopTrace k.entry k.a k.b k.output k.count at hm
  rcases List.mem_cons.mp hm with rfl | rem
  · exact atSite _ _ _ _ _ (by decide)
  · rcases List.mem_cons.mp rem with rfl | loop
    · exact atSite _ _ _ _ _ (by decide)
    · exact loopWidths _ _ _ e loop

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro l s trace t h run
    have status := (observedFacts l s t trace h run).2.2.2.2.2.2.1
    change (t.cpu.regs.get? .x10).getD 1 = 0
    simp [status]
  · intro l s trace t h run
    obtain ⟨_, _, _, _, _, platform, only⟩ := observedFacts l s t trace h run
    exact wordOut l s t h platform.2.1 _ only.2.2.2.2.2.2
  · intro l s trace t h run event hm
    change event ∈ trace at hm
    rw [(observedFacts l s t trace h run).1] at hm
    obtain ⟨loans, held⟩ := h.entry.grant.input
    exact traceSafe (key l s) held h.entry.grant.entryEven event hm
  · intro l s h
    obtain ⟨loans, held⟩ := h.entry.grant.input
    exact ⟨loans, held, held⟩
  · intro l s trace t h run
    obtain ⟨_, ret, next, regs, aux, platform, only⟩ := observedFacts l s t trace h run
    constructor
    · intro a apart
      unfold view
      rw [platform.2.1, only.2.2.2.2.2.2, patchWord_outside _ _ _ _ (h.outside a apart)]
    · have stack := (regs .x2 (by simp [EqualScratch])).symm.trans h.entry.stack
      exact ⟨ret, next, stack, regs, aux, platform, continueEqual .linuxRV l _ _ _ _ _ (word t) h.linked⟩
  · refine ⟨?_, ?_⟩
    · intro l s h
      obtain ⟨out, run, _⟩ := executed l s h
      exact ⟨_, out, run⟩
    · intro l s trace t h run
      obtain ⟨_, _, len, _⟩ := executed l s h
      change trace.length ≤ 9*(key l s).count + 10
      rw [(observedFacts l s t trace h run).1, len]
      exact Nat.le_refl _
  · intro l s trace t l' s' trace' t' h h' run run' same
    change key l s = key l' s' at same
    exact (observedFacts l s t trace h run).1.trans
      ((congrArg traceAt same).trans (observedFacts l' s' t' trace' h' run').1.symm)
  · intro l s trace t h run
    exact (observedFacts l s t trace h run).2.2.2.2.2.2
  · intro l s trace t h run
    change (List.filterMap (fun e : Registered.Event => if 0 < e.fetch then none else some ExternalAction.os) trace) = []
    rw [(observedFacts l s t trace h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e hm
    rw [if_pos (positiveFetch _ e hm)]

end Quic.Equal.RISCV64
