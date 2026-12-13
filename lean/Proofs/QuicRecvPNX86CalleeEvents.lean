import Proofs.QuicRecvPNX86CalleeFetch
import Proofs.QuicRangeInsertX86Call
import Proofs.QuicRangeRemoveX86Call

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Insert
open Quic.RangeInsert.X86_64
abbrev accesses := [0,4,33,54,58,62,66,82,86,93,99,105]

def Tagged (base : Address) (e : Event) : Prop :=
  ∃ off ∈ Linked.insertX86.starts, e.pc = Linked.addr base off ∧ e.data.isSome = accesses.contains off

private theorem tag (base : Address) (off : Nat) (data : Option Quic.RangeInsert.X86_64.Access)
    (site : off ∈ Linked.insertX86.starts) (kind : data.isSome = accesses.contains off) :
    Tagged base (event base off data) := ⟨off, site, rfl, kind⟩

private theorem entryTags (base : Address) (s : Cpu) (e : Event)
    (mem : e ∈ entryTrace base s) : Tagged base e := by
  have rejected : ∀ e ∈ rejectTrace base s.regs.rsp, Tagged base e := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply tag <;> first | rfl | decide
  unfold entryTrace at mem
  rcases List.mem_append.mp mem with pre | tail
  · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
    rcases pre with rfl | rfl | rfl | rfl <;> apply tag <;> first | rfl | decide
  split at tail
  · exact rejected e tail
  · rcases List.mem_append.mp tail with pre | tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
      rcases pre with rfl | rfl <;> apply tag <;> first | rfl | decide
    split at tail
    · exact rejected e tail
    · rcases List.mem_append.mp tail with pre | tail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
        rcases pre with rfl | rfl <;> apply tag <;> first | rfl | decide
      split at tail
      · simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl <;> apply tag <;> first | rfl | decide
      · rw [List.mem_append, List.mem_append] at tail
        rcases tail with (pre | middle) | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
          rcases pre with rfl | rfl <;> apply tag <;> first | rfl | decide
        · split at middle
          · rw [List.mem_singleton] at middle
            subst e
            apply tag <;> first | rfl | decide
          · cases middle
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl <;> apply tag <;> first | rfl | decide

private theorem loopTags (base space : Address) (cursor fuel : Nat) (e : Event)
    (mem : e ∈ loopTrace base space cursor fuel) : Tagged base e := by
  induction fuel generalizing cursor with
  | zero => cases mem
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply tag <;> first | rfl | decide
    · exact ih _ mem

theorem tags (base : Address) (s : Cpu) (e : Event)
    (mem : e ∈ callTrace base s) : Tagged base e := by
  unfold callTrace at mem
  split at mem
  · simp only [List.mem_append] at mem
    rcases mem with (mem | mem) | mem
    · exact entryTags _ _ _ mem
    · exact loopTags _ _ _ _ _ mem
    · simp only [exitTrace, discardTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
        apply tag <;> first | rfl | decide
  · exact entryTags _ _ _ mem


theorem observedIsSome (base : Address) (s : Cpu) (off : Nat) :
    (Quic.RangeInsert.X86_64.observe base s off).data.isSome = accesses.contains off := by
  simp only [Quic.RangeInsert.X86_64.observe, event]
  split <;> simp_all [accesses]

private theorem accessBounds : ∀ j : Fin accesses.length, accesses[j] < 2^64 := by decide +kernel

theorem normalized {base : Address} {s : Cpu} {old off : Nat} {e : Event}
    (pc : s.rip = Linked.addr base old) (seen : Quic.RangeInsert.X86_64.observe base s old = e)
    (wherePC : e.pc = Linked.addr base off) (bound : off < 2^64)
    (tagged : e.data.isSome = accesses.contains off) :
    Quic.RangeInsert.X86_64.observe base s off = e := by
  have pos : s.rip = Linked.addr base off := by rw [← wherePC, ← seen]; exact pc
  by_cases someData : e.data.isSome = true
  · have h : accesses.contains old = true := by rw [← observedIsSome base s old, seen, someData]
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp h)
    have oldBound : old < 2^64 := by rw [← eq]; exact accessBounds ⟨j, hj⟩
    have equal : old = off := (relativeAt base oldBound).symm.trans (by rw [← pc, pos, relativeAt base bound])
    simpa only [equal] using seen
  · have noneData : e.data = none := by
      cases h : e.data with
      | none => rfl
      | some _ => exact (someData (by rw [h]; rfl)).elim
    have empty : (Quic.RangeInsert.X86_64.observe base s off).data.isSome = false := by
      rw [observedIsSome base s off, ← tagged, noneData]
      rfl
    have newNone : (Quic.RangeInsert.X86_64.observe base s off).data = none := by
      cases h : (Quic.RangeInsert.X86_64.observe base s off).data with
      | none => rfl
      | some _ => simp [h] at empty
    have samePC : (Quic.RangeInsert.X86_64.observe base s off).pc = e.pc := wherePC.symm
    have sameData := newNone.trans noneData.symm
    generalize Quic.RangeInsert.X86_64.observe base s off = actual at samePC sameData ⊢
    cases e
    cases actual
    congr <;> first | exact samePC | exact sameData

end Insert

namespace Remove
open Quic.RangeRemove.X86_64
abbrev accesses := [0,4,41,44,48,52,64,70,76]

def Tagged (base : Address) (e : Event) : Prop :=
  ∃ off ∈ Linked.removeX86.starts, e.pc = Linked.addr base off ∧ e.data.isSome = accesses.contains off

private theorem tag (base : Address) (off : Nat) (data : Option Quic.RangeRemove.X86_64.Access)
    (site : off ∈ Linked.removeX86.starts) (kind : data.isSome = accesses.contains off) :
    Tagged base (event base off data) := ⟨off, site, rfl, kind⟩

private theorem entryTags (base : Address) (s : Cpu) (e : Event)
    (mem : e ∈ entryTrace base s) : Tagged base e := by
  have rejected : ∀ e ∈ rejectTrace base s.regs.rsp, Tagged base e := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply tag <;> first | rfl | decide
  unfold entryTrace at mem
  rcases List.mem_append.mp mem with pre | tail
  · simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
    rcases pre with rfl | rfl | rfl <;> apply tag <;> first | rfl | decide
  split at tail
  · rcases List.mem_cons.mp tail with rfl | other
    · apply tag <;> first | rfl | decide
    · exact rejected e other
  · rcases List.mem_append.mp tail with pre | tail
    · simp only [safeTrace, List.mem_cons, List.not_mem_nil, or_false] at pre
      rcases pre with rfl | rfl <;> apply tag <;> first | rfl | decide
    · split at tail
      · rcases List.mem_cons.mp tail with rfl | other
        · apply tag <;> first | rfl | decide
        · exact rejected e other
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl <;> apply tag <;> first | rfl | decide

private theorem loopTags (base space : Address) (cursor fuel : Nat) (e : Event)
    (mem : e ∈ loopTrace base space cursor fuel) : Tagged base e := by
  induction fuel generalizing cursor with
  | zero => cases mem
  | succ fuel ih =>
    change e ∈ iterationTrace base (rangeAddr space (cursor+1)) ++ loopTrace base space (cursor+1) fuel at mem
    rw [List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply tag <;> first | rfl | decide
    · exact ih _ mem

theorem tags (base : Address) (s : Cpu) (e : Event)
    (mem : e ∈ callTrace base s) : Tagged base e := by
  unfold callTrace at mem
  dsimp only at mem
  split at mem
  · simp only [List.mem_append] at mem
    rcases mem with (mem | mem) | mem
    · exact entryTags _ _ _ mem
    · exact loopTags _ _ _ _ _ mem
    · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply tag <;> first | rfl | decide
  · exact entryTags _ _ _ mem


theorem observedIsSome (base : Address) (s : Cpu) (off : Nat) :
    (Quic.RangeRemove.X86_64.observe base s off).data.isSome = accesses.contains off := by
  simp only [Quic.RangeRemove.X86_64.observe, event]
  split <;> simp_all [accesses]

private theorem accessBounds : ∀ j : Fin accesses.length, accesses[j] < 2^64 := by decide +kernel

theorem normalized {base : Address} {s : Cpu} {old off : Nat} {e : Event}
    (pc : s.rip = Linked.addr base old) (seen : Quic.RangeRemove.X86_64.observe base s old = e)
    (wherePC : e.pc = Linked.addr base off) (bound : off < 2^64)
    (tagged : e.data.isSome = accesses.contains off) :
    Quic.RangeRemove.X86_64.observe base s off = e := by
  have pos : s.rip = Linked.addr base off := by rw [← wherePC, ← seen]; exact pc
  by_cases someData : e.data.isSome = true
  · have h : accesses.contains old = true := by rw [← observedIsSome base s old, seen, someData]
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp h)
    have oldBound : old < 2^64 := by rw [← eq]; exact accessBounds ⟨j, hj⟩
    have equal : old = off := (relativeAt base oldBound).symm.trans (by rw [← pc, pos, relativeAt base bound])
    simpa only [equal] using seen
  · have noneData : e.data = none := by
      cases h : e.data with
      | none => rfl
      | some _ => exact (someData (by rw [h]; rfl)).elim
    have empty : (Quic.RangeRemove.X86_64.observe base s off).data.isSome = false := by
      rw [observedIsSome base s off, ← tagged, noneData]
      rfl
    have newNone : (Quic.RangeRemove.X86_64.observe base s off).data = none := by
      cases h : (Quic.RangeRemove.X86_64.observe base s off).data with
      | none => rfl
      | some _ => simp [h] at empty
    have samePC : (Quic.RangeRemove.X86_64.observe base s off).pc = e.pc := wherePC.symm
    have sameData := newNone.trans noneData.symm
    generalize Quic.RangeRemove.X86_64.observe base s off = actual at samePC sameData ⊢
    cases e
    cases actual
    congr <;> first | exact samePC | exact sameData

end Remove

end Quic.RecvPN.X86_64
