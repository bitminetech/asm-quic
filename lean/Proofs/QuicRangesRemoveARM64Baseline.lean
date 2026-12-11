import Expected.QuicRangesRemoveARM64Baseline
import Proofs.QuicRangesRemoveARM64Call
import Proofs.QuicRangesRemoveARM64Bytes
import Proofs.QuicRangesRemoveBaseline

namespace Quic.RangesRemove.ARM64

open Arm64 Quic.RangesRemove.Registered
open Quic.Put24.Contract (Load)

private theorem step_det {base : Word} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

private theorem trace_det {base : BitVec 64} {events : List Event} {s t u : State}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ step _ ih =>
    cases other with
    | next _ _ step' rest =>
      cases step_det step step'
      exact ih rest

private theorem ordinary_site (base : BitVec 64) (n : Nat) (h : n ∈ List.range 21) :
    base + BitVec.ofNat 64 (n * 4) ∈ ordinary base :=
  List.mem_map_of_mem (f := (fun off => base + BitVec.ofNat 64 (off * 4))) h

private theorem iterationTrace_ordinary (base src : BitVec 64) (e : Event)
    (member : e ∈ iterationTrace base src) : e.pc ∈ ordinary base := by
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_site base 7 (by decide)
  · exact ordinary_site base 8 (by decide)
  · exact ordinary_site base 9 (by decide)
  · exact ordinary_site base 10 (by decide)
  · exact ordinary_site base 11 (by decide)
  · exact ordinary_site base 12 (by decide)
  · exact ordinary_site base 13 (by decide)
  · exact ordinary_site base 14 (by decide)

private theorem exitTrace_ordinary (base space : BitVec 64) (e : Event)
    (member : e ∈ exitTrace base space) : e.pc ∈ ordinary base := by
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_site base 7 (by decide)
  · exact ordinary_site base 8 (by decide)
  · exact ordinary_site base 9 (by decide)
  · exact ordinary_site base 15 (by decide)
  · exact ordinary_site base 16 (by decide)
  · exact ordinary_site base 17 (by decide)
  · exact ordinary_site base 18 (by decide)

private theorem preloadTrace_ordinary (base : BitVec 64) (s : State) (e : Event)
    (member : e ∈ preloadTrace base s) : e.pc ∈ ordinary base := by
  simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ordinary_site base 0 (by decide)
  · exact ordinary_site base 1 (by decide)
  · exact ordinary_site base 2 (by decide)

private theorem rejectTrace_ordinary (base : BitVec 64) (e : Event)
    (member : e ∈ rejectTrace base) : e.pc ∈ ordinary base := by
  simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ordinary_site base 19 (by decide)
  · exact ordinary_site base 20 (by decide)

private theorem entryTrace_ordinary (base : BitVec 64) (s : State) (e : Event)
    (h : e ∈ entryTrace base s) : e.pc ∈ ordinary base := by
  unfold entryTrace at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact preloadTrace_ordinary base s e h
  · split at h
    · rcases List.mem_cons.mp h with rfl | member
      · exact ordinary_site base 3 (by decide)
      · exact rejectTrace_ordinary base e member
    · split at h
      · rw [List.mem_append] at h
        rcases h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact ordinary_site base 3 (by decide)
          · exact ordinary_site base 4 (by decide)
          · exact ordinary_site base 5 (by decide)
        · exact rejectTrace_ordinary base e h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact ordinary_site base 3 (by decide)
        · exact ordinary_site base 4 (by decide)
        · exact ordinary_site base 5 (by decide)
        · exact ordinary_site base 6 (by decide)

private theorem loopTrace_ordinary (base space : BitVec 64) (cursor fuel : Nat) (e : Event)
    (h : e ∈ loopTrace base space cursor fuel) : e.pc ∈ ordinary base := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr space (cursor+1)) ++ loopTrace base space (cursor+1) fuel at h
    rcases List.mem_append.mp h with h | h
    · exact iterationTrace_ordinary _ _ _ h
    · exact ih _ h

private theorem callTrace_ordinary (base : BitVec 64) (s : State) (e : Event)
    (h : e ∈ callTrace base s) : e.pc ∈ ordinary base := by
  unfold callTrace at h
  dsimp only at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact entryTrace_ordinary _ _ _ h
    · exact loopTrace_ordinary _ _ _ _ _ h
    · exact exitTrace_ordinary _ _ _ h
  · exact entryTrace_ordinary _ _ _ h

private theorem registered_post (os : OS) (load : Load os.profile) (s t : State)
    (entry : LoadedEntry os load s) (run : Traced load.actualEntry (callTrace load.actualEntry s) s t) :
    t.readReg64 (.gpr 0) = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
    bytes t.mem = byteAfter (bytes s.mem) (s.readReg64 (.gpr 0)).toNat (index s).toNat (capacity s).toNat ∧
    (registered os).returned load s t := by
  obtain ⟨u, actual, ret, sp, live, code, memory, saved⟩ := call_traced load.actualEntry s entry.core
  cases trace_det run actual
  refine ⟨code, ?_, ret.trans entry.continuation, sp, live, saved⟩
  rw [memory]
  exact byte_bridge s entry.extent

private theorem same_trace (os : OS) : PublicTrace (registered os) := by
  intro load other s t _ _ eq
  have base := congrArg Public.base eq
  have space := congrArg Public.state eq
  have indexPtr := congrArg Public.indexPtr eq
  have stack := congrArg Public.sp eq
  have n := congrArg Public.count eq
  have i := congrArg Public.index eq
  have cap := congrArg Public.capacity eq
  dsimp [registered] at base space indexPtr stack n i cap
  change s.readReg64 (.gpr 0) = t.readReg64 (.gpr 0) at space
  change s.readReg64 (.gpr 1) = t.readReg64 (.gpr 1) at indexPtr
  change callTrace load.actualEntry s = callTrace other.actualEntry t
  simp only [callTrace, entryTrace, preloadTrace, base, space, indexPtr, n, i, cap]

private def data (e : Event) : Option Data :=
  e.data.map fun
    | .read a => .read a 8
    | .write a => .write a 8
    | .readByte a => .read a 1
    | .writeByte a => .write a 1
    | .readPair a => .read a 16
    | .writePair a => .write a 16

private theorem loopTrace_data (base : BitVec 64) (key : Public) (cursor fuel : Nat)
    (fits : (Quic.Baseline.Region.mk key.state (listSize key.capacity)).Valid)
    (stop : cursor + fuel < key.capacity)
    (e : Event) (member : e ∈ loopTrace base key.state cursor fuel) :
    permitted key false (data e) := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr key.state (cursor+1)) ++ loopTrace base key.state (cursor+1) fuel at member
    rcases List.mem_append.mp member with member | member
    · have slot (i : Nat) (bound : i < key.capacity) :
          within ⟨key.state, listSize key.capacity⟩ (rangeAddr key.state i) 16 := by
        have h := word_within (off := 8 + 16 * i) (width := 16) fits (by
          change 8 + 16 * i + 16 ≤ listSize key.capacity
          unfold listSize
          omega)
        simpa [rangeAddr, BitVec.ofNat_add, BitVec.add_assoc] using h
      have writeCurrent :
          permitted key false (some (.write (rangeAddr key.state (cursor+1) - 16) 16)) := by
        change within _ _ 16
        rw [rangeAddr, preceding_low]
        exact slot cursor (by omega)
      have readNext :
          permitted key false (some (.read (rangeAddr key.state (cursor+1)) 16)) :=
        Or.inl (slot (cursor+1) (by omega))
      simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact readNext
      · exact writeCurrent
      · exact trivial
      · exact trivial
    · exact ih _ (by omega) member

private theorem exitTrace_data (base : BitVec 64) (key : Public)
    (fits : (Quic.Baseline.Region.mk key.state (listSize key.capacity)).Valid)

    (e : Event) (member : e ∈ exitTrace base key.state) : permitted key false (data e) := by
  have writeCount : permitted key false (some (.write key.state 1)) := count_byte fits
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact writeCount
  · exact trivial
  · exact trivial

private theorem callTrace_data (os : OS) (load : Load os.profile) (s : State)
    (en : LoadedEntry os load s) (e : Event) (member : e ∈ callTrace load.actualEntry s) :
    permitted ((registered os).publicKey load s) false (data e) := by
  let base := load.actualEntry
  let key := (registered os).publicKey load s
  have readCount : permitted key false (some (.read key.state 1)) := Or.inl (count_byte en.extent)
  have readIndex : permitted key false (some (.read key.indexPtr 16)) :=
    Or.inr (Or.inl (word_base en.indexExtent (by change 16 ≤ 16; decide)))
  have reject : ∀ e ∈ rejectTrace base, permitted key false (data e) := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · trivial
    · trivial
  have entry : ∀ e ∈ entryTrace base s, permitted key false (data e) := by
    intro e h
    unfold entryTrace at h
    rcases List.mem_append.mp h with head | tail
    · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl
      · exact readCount
      · exact readIndex
      · trivial
    · split at tail
      · rcases List.mem_cons.mp tail with rfl | tail
        · trivial
        · exact reject e tail
      · split at tail
        · rcases List.mem_append.mp tail with tail | tail
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
            rcases tail with rfl | rfl | rfl <;> trivial
          · exact reject e tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl | rfl | rfl <;> trivial
  unfold callTrace at member
  dsimp only at member
  split at member
  · rename_i valid
    simp only [List.mem_append] at member
    rcases member with (head | loop) | tail
    · exact entry e head
    · apply loopTrace_data base key _ _ en.extent _ e loop
      change (index s).toNat + ((count s).toNat - 1 - (index s).toNat) < (capacity s).toNat
      omega
    · exact exitTrace_data base key en.extent e tail
  · exact entry e member

private theorem equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  refine Registered.baseline (registered os) ?_ ?_ ?_ ?_ ?_ (same_trace os) ?_ ?_
  · intro load s
    change Quic.RangesRemove.count (bytes s.mem) (s.readReg64 (.gpr 0)).toNat = (count s).toNat
    have h : (s.readReg64 (.gpr 0#5)).toNat < 18446744073709551616 := (s.readReg64 (.gpr 0)).isLt
    simp [Quic.RangesRemove.count, ARM64.count, bytes, h,
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  · intro load s t en run
    exact (registered_post os load s t en run).1
  · intro load s t en run
    exact (registered_post os load s t en run).2.1
  · intro load s t en run
    exact (registered_post os load s t en run).2.2
  · constructor
    · intro load s en
      obtain ⟨t, trace, _⟩ := call_traced load.actualEntry s en.core
      exact ⟨t, trace⟩
    · intro load s _ en _
      obtain ⟨eq, bound⟩ := trace_length load.actualEntry s en.core.capacitySupported
      exact eq.symm ▸ bound
  · intro load s _ _ _
    exact actions_none _ _ _ (callTrace_ordinary load.actualEntry s)
  · intro load s _ en _ e member
    exact callTrace_data os load s en e member

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.RangesRemove.ARM64
