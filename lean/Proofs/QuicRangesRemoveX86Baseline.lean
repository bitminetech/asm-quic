import Expected.QuicRangesRemoveX86Baseline
import Proofs.QuicRangesRemoveX86Call
import Proofs.QuicRangesRemoveX86Bytes
import Proofs.QuicRangesRemoveBaseline

namespace Quic.RangesRemove.X86_64

open X86 Quic.RangesRemove.Registered
open Quic.Put24.Contract (Load)

private theorem trace_det {base : BitVec 64} {events : List Event} {s t u : Cpu}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ _ loaded _ ih =>
    cases other with
    | next _ _ _ loaded' rest =>
      cases Option.some.inj (loaded.symm.trans loaded')
      exact ih rest

private theorem ordinary_site (base : BitVec 64) (n : Nat) (h : n ∈ offsets) :
    addr base n ∈ ordinary base :=
  List.mem_map_of_mem (f := (addr base)) h

private theorem iterationTrace_ordinary (base src : BitVec 64) (e : Event)
    (member : e ∈ iterationTrace base src) : e.pc ∈ ordinary base := by
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_site base 21 (by decide)
  · exact ordinary_site base 25 (by decide)
  · exact ordinary_site base 28 (by decide)
  · exact ordinary_site base 30 (by decide)
  · exact ordinary_site base 33 (by decide)
  · exact ordinary_site base 37 (by decide)
  · exact ordinary_site base 40 (by decide)
  · exact ordinary_site base 43 (by decide)
  · exact ordinary_site base 47 (by decide)
  · exact ordinary_site base 51 (by decide)
  · exact ordinary_site base 55 (by decide)
  · exact ordinary_site base 58 (by decide)

private theorem exitTrace_ordinary (base space stack : BitVec 64) (e : Event)
    (member : e ∈ exitTrace base space stack) : e.pc ∈ ordinary base := by
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary_site base 21 (by decide)
  · exact ordinary_site base 25 (by decide)
  · exact ordinary_site base 28 (by decide)
  · exact ordinary_site base 60 (by decide)
  · exact ordinary_site base 62 (by decide)
  · exact ordinary_site base 64 (by decide)
  · exact ordinary_site base 66 (by decide)

private theorem preloadTrace_ordinary (base : BitVec 64) (s : Cpu) (e : Event)
    (member : e ∈ preloadTrace base s) : e.pc ∈ ordinary base := by
  simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ordinary_site base 0 (by decide)
  · exact ordinary_site base 3 (by decide)
  · exact ordinary_site base 6 (by decide)

private theorem rejectTrace_ordinary (base stack : BitVec 64) (e : Event)
    (member : e ∈ rejectTrace base stack) : e.pc ∈ ordinary base := by
  simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ordinary_site base 67 (by decide)
  · exact ordinary_site base 72 (by decide)

private theorem safeTrace_ordinary (base : BitVec 64) (e : Event)
    (member : e ∈ safeTrace base) : e.pc ∈ ordinary base := by
  simp only [safeTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ordinary_site base 10 (by decide)
  · exact ordinary_site base 12 (by decide)

private theorem entryTrace_ordinary (base : BitVec 64) (s : Cpu) (e : Event)
    (h : e ∈ entryTrace base s) : e.pc ∈ ordinary base := by
  unfold entryTrace at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact preloadTrace_ordinary base s e h
  · split at h
    · rcases List.mem_cons.mp h with rfl | member
      · exact ordinary_site base 10 (by decide)
      · exact rejectTrace_ordinary base s.regs.rsp e member
    · rw [List.mem_append] at h
      rcases h with h | h
      · exact safeTrace_ordinary base e h
      · split at h
        · rcases List.mem_cons.mp h with rfl | member
          · exact ordinary_site base 15 (by decide)
          · exact rejectTrace_ordinary base s.regs.rsp e member
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact ordinary_site base 15 (by decide)
          · exact ordinary_site base 17 (by decide)

private theorem loopTrace_ordinary (base space : BitVec 64) (cursor fuel : Nat) (e : Event)
    (h : e ∈ loopTrace base space cursor fuel) : e.pc ∈ ordinary base := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr space (cursor+1)) ++ loopTrace base space (cursor+1) fuel at h
    rcases List.mem_append.mp h with h | h
    · exact iterationTrace_ordinary _ _ _ h
    · exact ih _ h

private theorem callTrace_ordinary (base : BitVec 64) (s : Cpu) (e : Event)
    (h : e ∈ callTrace base s) : e.pc ∈ ordinary base := by
  unfold callTrace at h
  dsimp only at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact entryTrace_ordinary _ _ _ h
    · exact loopTrace_ordinary _ _ _ _ _ h
    · exact exitTrace_ordinary _ _ _ _ h
  · exact entryTrace_ordinary _ _ _ h

private theorem registered_post (os : OS) (load : Load os.profile) (s t : Cpu)
    (entry : LoadedEntry os load s) (run : Traced load.actualEntry (callTrace load.actualEntry s) s t) :
    t.regs.rax = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
    bytes t.mem = byteAfter (bytes s.mem) s.regs.rdi.toNat (index s).toNat (capacity s).toNat ∧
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
  change callTrace load.actualEntry s = callTrace other.actualEntry t
  simp only [callTrace, entryTrace, preloadTrace, base, space, indexPtr, stack, n, i, cap]

private def data (e : Event) : Option Data :=
  e.data.map fun
    | .read a => .read a 8
    | .write a => .write a 8
    | .readByte a => .read a 1
    | .writeByte a => .write a 1

private theorem loopTrace_data (base : BitVec 64) (key : Public) (cursor fuel : Nat)
    (fits : (Quic.Baseline.Region.mk key.state (listSize key.capacity)).Valid)
    (stop : cursor + fuel < key.capacity)
    (e : Event) (member : e ∈ loopTrace base key.state cursor fuel) :
    permitted key true (data e) := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr key.state (cursor+1)) ++ loopTrace base key.state (cursor+1) fuel at member
    rcases List.mem_append.mp member with member | member
    · have readNext (half : Nat) (h : half ≤ 8) :
          permitted key true (some (.read (rangeAddr key.state (cursor+1) + BitVec.ofNat 64 half) 8)) :=
        Or.inl (word_slot fits (by omega) h)
      have writeCurrent (half : Nat) (h : half = 0 ∨ half = 8) :
          permitted key true (some (.write (rangeAddr key.state (cursor+1) - (16 - BitVec.ofNat 64 half)) 8)) := by
        change within ⟨key.state, (listSize key.capacity)⟩ _ 8
        rcases h with rfl | rfl
        · change within _ (rangeAddr key.state (cursor+1) - 16) 8
          rw [rangeAddr, preceding_low]
          simpa using word_slot (i := cursor) (half := 0) fits (by omega) (by decide)
        · change within _ (rangeAddr key.state (cursor+1) - 8) 8
          rw [rangeAddr, preceding_high]
          exact word_slot (i := cursor) (half := 8) fits (by omega) (by decide)
      simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact by simpa [data, event, BitVec.add_zero] using readNext 0 (by decide)
      · exact writeCurrent 0 (.inl rfl)
      · exact readNext 8 (by decide)
      · exact writeCurrent 8 (.inr rfl)
      · exact trivial
      · exact trivial
    · exact ih _ (by omega) member

private theorem exitTrace_data (base : BitVec 64) (key : Public)
    (fits : (Quic.Baseline.Region.mk key.state (listSize key.capacity)).Valid)
    (stackFits : (Quic.Baseline.Region.mk key.sp 8).Valid)
    (e : Event) (member : e ∈ exitTrace base key.state key.sp) : permitted key true (data e) := by
  have writeCount : permitted key true (some (.write key.state 1)) := count_byte fits
  have readStack : permitted key true (some (.read key.sp 8)) :=
    Or.inr (Or.inr ⟨rfl, word_base stackFits (by change 8 ≤ 8; decide)⟩)
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact writeCount
  · exact trivial
  · exact readStack

private theorem callTrace_data (os : OS) (load : Load os.profile) (s : Cpu)
    (en : LoadedEntry os load s) (e : Event) (member : e ∈ callTrace load.actualEntry s) :
    permitted ((registered os).publicKey load s) true (data e) := by
  let base := load.actualEntry
  let key := (registered os).publicKey load s
  have readCount : permitted key true (some (.read key.state 1)) := Or.inl (count_byte en.extent)
  have readIndex : permitted key true (some (.read key.indexPtr 8)) :=
    Or.inr (Or.inl (word_base en.indexExtent (by change 8 ≤ 16; decide)))
  have readCapacity : permitted key true (some (.read (key.indexPtr + 8) 8)) :=
    Or.inr (Or.inl (word_within (off := 8) en.indexExtent (by change 8 + 8 ≤ 16; decide)))
  have readStack : permitted key true (some (.read key.sp 8)) :=
    Or.inr (Or.inr ⟨rfl, word_base en.stackExtent (by change 8 ≤ 8; decide)⟩)
  have reject : ∀ e ∈ rejectTrace base key.sp, permitted key true (data e) := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · trivial
    · exact readStack
  have entry : ∀ e ∈ entryTrace base s, permitted key true (data e) := by
    intro e h
    unfold entryTrace at h
    rcases List.mem_append.mp h with head | tail
    · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl
      · exact readCount
      · exact readIndex
      · exact readCapacity
    · split at tail
      · rcases List.mem_cons.mp tail with rfl | tail
        · trivial
        · exact reject e tail
      · rcases List.mem_append.mp tail with tail | tail
        · simp only [safeTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl <;> trivial
        · split at tail
          · rcases List.mem_cons.mp tail with rfl | tail
            · trivial
            · exact reject e tail
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
            rcases tail with rfl | rfl <;> trivial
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
    · exact exitTrace_data base key en.extent en.stackExtent e tail
  · exact entry e member

private theorem equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  refine Registered.baseline (registered os) ?_ ?_ ?_ ?_ ?_ (same_trace os) ?_ ?_
  · intro load s
    change Quic.RangesRemove.count (bytes s.mem) s.regs.rdi.toNat = (count s).toNat
    have h := s.regs.rdi.isLt
    simp [Quic.RangesRemove.count, X86_64.count, bytes, h,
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

end Quic.RangesRemove.X86_64
