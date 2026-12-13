import Proofs.QuicRecvPNX86CalleeEntry

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def WriteSpace (r : Region) (e : Access) : Prop :=
  ∀ p, e.write = some (p, 8) → Fits r p 8


namespace Insert
open Quic.RangeInsert.X86_64

theorem entryNoStore (base : Address) (s : Cpu) (e : Event) (mem : e ∈ entryTrace base s) :
    ∀ p, e.data ≠ some (.write p) := by
  have rejected : ∀ e ∈ rejectTrace base s.regs.rsp, ∀ p, e.data ≠ some (.write p) := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [event]
  unfold entryTrace at mem
  rcases List.mem_append.mp mem with pre | tail
  · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
    rcases pre with rfl | rfl | rfl | rfl <;> simp [event]
  split at tail
  · exact rejected e tail
  · rcases List.mem_append.mp tail with pre | tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
      rcases pre with rfl | rfl <;> simp [event]
    split at tail
    · exact rejected e tail
    · rcases List.mem_append.mp tail with pre | tail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
        rcases pre with rfl | rfl <;> simp [event]
      split at tail
      · simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl <;> simp [event]
      · rw [List.mem_append, List.mem_append] at tail
        rcases tail with (pre | middle) | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
          rcases pre with rfl | rfl <;> simp [event]
        · split at middle
          · rw [List.mem_singleton] at middle
            subst e
            simp [event]
          · cases middle
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl <;> simp [event]

theorem writeData {base : Address} {e : Event} {p : Address}
    (store : (traceAccess base e).write = some (p, 8)) : e.data = some (.write p) := by
  unfold traceAccess at store
  cases h : e.data with
  | none => simp [access, dataEvent, h] at store
  | some data =>
    cases data <;> simp [access, dataEvent, h] at store
    subst p
    rfl

private theorem loopWrites {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {cursor fuel : Nat} (cap : cursor < 12) {e : Event}
    (mem : e ∈ loopTrace base g.layout.space.base cursor fuel) {p : Address}
    (write : e.data = some (.write p)) : Fits g.layout.spaceRegion p 8 := by
  induction fuel generalizing cursor with
  | zero => cases mem
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [event] at write
      · rw [← write, show rangeAddr g.layout.space.base cursor - 80#64 + 80#64 =
          rangeAddr g.layout.space.base cursor + (0 : Word) by bv_omega]
        exact rangeFieldFits loaded cap (Or.inl rfl)
      · rw [← write, show rangeAddr g.layout.space.base cursor - 80#64 + 88#64 =
          rangeAddr g.layout.space.base cursor + (8 : Word) by bv_omega]
        exact rangeFieldFits loaded cap (Or.inr rfl)
    · exact ih (by omega) mem

private theorem exitWrites {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base stack : Address} {i : Nat} (cap : i < 12) {e : Event}
    (mem : e ∈ exitTrace base (rangeAddr g.layout.space.base i - 80) g.layout.space.base stack)
    {p : Address} (write : e.data = some (.write p)) : Fits g.layout.spaceRegion p 8 := by
  simp only [exitTrace, discardTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
    simp [event] at write
  · rw [← write, show rangeAddr g.layout.space.base i - 80#64 + 80#64 =
        rangeAddr g.layout.space.base i + (0 : Word) by bv_omega]
    exact rangeFieldFits loaded cap (Or.inl rfl)
  · rw [← write, show rangeAddr g.layout.space.base i - 80#64 + 88#64 =
        rangeAddr g.layout.space.base i + (8 : Word) by bv_omega]
    exact rangeFieldFits loaded cap (Or.inr rfl)
  · rw [← write]
    exact countFieldFits loaded

theorem writes {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {s : Cpu} (space : s.regs.rdi = g.layout.space.base) {e : Event}
    (mem : e ∈ callTrace base s) : WriteSpace g.layout.spaceRegion (traceAccess base e) := by
  intro p event
  have write := writeData event
  unfold callTrace at mem
  split at mem
  · rename_i active
    simp only [List.mem_append, space] at mem
    rcases mem with (entry | loop) | exit
    · exact (entryNoStore base s e entry p write).elim
    · have cap : (insertionCursor s).toNat < 12 := by
        unfold insertionCursor
        split
        · rename_i full
          have n : count s = 12#64 := BitVec.eq_of_toNat_eq full
          simp [n]
        · omega
      exact loopWrites loaded cap loop write
    · exact exitWrites loaded active.2 exit write
  · exact (entryNoStore base s e mem p write).elim

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

theorem entryNoStore (base : Address) (s : Cpu) (e : Event) (mem : e ∈ entryTrace base s) :
    ∀ p, e.data ≠ some (.write p) := by
  have rejected : ∀ e ∈ rejectTrace base s.regs.rsp, ∀ p, e.data ≠ some (.write p) := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [event]
  unfold entryTrace at mem
  rcases List.mem_append.mp mem with pre | tail
  · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
    rcases pre with rfl | rfl | rfl <;> simp [event]
  split at tail
  · rcases List.mem_cons.mp tail with rfl | other
    · simp [event]
    · exact rejected e other
  · rcases List.mem_append.mp tail with pre | tail
    · simp only [safeTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
      rcases pre with rfl | rfl <;> simp [event]
    · split at tail
      · rcases List.mem_cons.mp tail with rfl | other
        · simp [event]
        · exact rejected e other
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl <;> simp [event]

theorem writeData {base : Address} {e : Event} {p : Address}
    (store : (traceAccess base e).write = some (p, 8)) : e.data = some (.write p) := by
  unfold traceAccess at store
  cases h : e.data with
  | none => simp [access, dataEvent, h] at store
  | some data =>
    cases data <;> simp [access, dataEvent, h] at store
    subst p
    rfl

private theorem previousRange (space : Address) (i : Nat) :
    rangeAddr space (i+1) - 16#64 = rangeAddr space i + (0 : Word) ∧
      rangeAddr space (i+1) - 8#64 = rangeAddr space i + (8 : Word) := by
  simp only [rangeAddr, Nat.mul_add, BitVec.ofNat_add]
  constructor <;> bv_omega

private theorem loopWrites {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {cursor fuel : Nat} (cap : cursor + fuel ≤ 12) {e : Event}
    (mem : e ∈ loopTrace base g.layout.space.base cursor fuel) {p : Address}
    (write : e.data = some (.write p)) : Fits g.layout.spaceRegion p 8 := by
  induction fuel generalizing cursor with
  | zero => cases mem
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr g.layout.space.base (cursor+1)) ++
      loopTrace base g.layout.space.base (cursor+1) fuel at mem
    rw [List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [event] at write
      · rw [← write, (previousRange _ _).1]
        exact rangeFieldFits loaded (by omega) (Or.inl rfl)
      · rw [← write, (previousRange _ _).2]
        exact rangeFieldFits loaded (by omega) (Or.inr rfl)
    · exact ih (by omega) mem

theorem writes {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {s : Cpu} (space : s.regs.rdi = g.layout.space.base) {e : Event}
    (mem : e ∈ callTrace base s) : WriteSpace g.layout.spaceRegion (traceAccess base e) := by
  intro p eventSeen
  have write := writeData eventSeen
  unfold callTrace at mem
  dsimp only at mem
  split at mem
  · rename_i active
    simp only [List.mem_append, space] at mem
    rcases mem with (entry | loop) | exit
    · exact (entryNoStore base s e entry p write).elim
    · exact loopWrites loaded (by omega) loop write
    · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at write
      rw [← write]
      exact countFieldFits loaded
  · exact (entryNoStore base s e mem p write).elim

end Remove

end Quic.RecvPN.X86_64
