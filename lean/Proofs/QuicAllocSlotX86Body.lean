import Proofs.QuicAllocSlotX86Loop

namespace Quic.AllocSlot.X86_64

open X86 Registered

def zeroWords (slot : Val) : Nat → Mem → Mem
  | 0, m => m
  | n+1, m => zeroWords slot n (m.writeSize .q (slot + BitVec.ofNat 64 (8*(n+1))) 0)

structure BodyFrame (s t : Cpu) : Prop where
  saved : Saved s t
  base : t.regs.rdi = s.regs.rdi
  slot : t.regs.r8 = s.regs.r8
  out : t.regs.rcx = s.regs.rcx
  stack : t.regs.rsp = s.regs.rsp

theorem BodyFrame.trans {s t u : Cpu} (a : BodyFrame s t) (b : BodyFrame t u) : BodyFrame s u :=
  ⟨a.saved.trans b.saved, b.base.trans a.base, b.slot.trans a.slot, b.out.trans a.out,
    b.stack.trans a.stack⟩

private theorem wordFrame (p : Public) (s : Cpu) (last : Bool) :
    BodyFrame s (clearedWord p.entry s last) := by
  refine ⟨⟨rfl, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro r h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordsTrace (p : Public) (slot : Val) (n : Nat) :
    ((List.range (n+1)).reverse.flatMap (fun i => zeroTrace p slot (i+1))) =
      zeroTrace p slot (n+1) ++ ((List.range n).reverse.flatMap (fun i => zeroTrace p slot (i+1))) := by
  rw [List.range_succ, List.reverse_append, List.flatMap_append]
  rfl

theorem clearBody (p : Public) (s : Cpu) (slot : Val) (n : Nat) (bound : n < 315)
    (im : HasImage p.entry s.mem) (live : s.ms = none)
    (pc : s.rip = addr p.entry (if n = 0 then 63 else 45))
    (regSlot : s.regs.r8 = slot) (remaining : s.regs.rdx = BitVec.ofNat 64 (8*(n+1)))
    (grants : ∀ j, 1 ≤ j → j ≤ n → CodeApart p.entry (slot + BitVec.ofNat 64 (8*j)) 8)
    (canon : canonical (addr p.entry 45) = true) :
    ∃ t, Steps p.entry ((List.range n).reverse.flatMap (fun i => zeroTrace p slot (i+1))) s t ∧
      BodyFrame s t ∧ HasImage p.entry t.mem ∧ t.rip = addr p.entry 63 ∧
      t.mem = zeroWords slot n s.mem := by
  induction n generalizing s with
  | zero => exact ⟨s, .nil _, ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩, im, pc, rfl⟩
  | succ n ih =>
    have diff : s.regs.rdx-8 = BitVec.ofNat 64 (8*(n+1)) := by
      rw [remaining, show 8 * (n+1+1) = 8*(n+1)+8 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have isLast : (s.regs.rdx-8 == 8) = decide (n = 0) := by
      rw [diff]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro e
        have h := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        change 8*(n+1) = 8 at h
        omega
      · intro h
        subst n
        rfl
    let u := clearedWord p.entry s (decide (n = 0))
    have apart : CodeApart p.entry (s.regs.r8+(s.regs.rdx-8)) 8 := by
      rw [regSlot, diff]
      exact grants (n+1) (by omega) (by omega)
    have one := clear_steps p s (decide (n = 0)) im live pc apart isLast canon
    have front : Steps p.entry (zeroTrace p slot (n+1)) s u := by
      simpa only [zeroTrace, regSlot, diff] using one
    have frame : BodyFrame s u := wordFrame p s _
    have imageU : HasImage p.entry u.mem := image_write _ _ _ _ .q im apart
    have newPC : u.rip = addr p.entry (if n = 0 then 63 else 45) := by
      change addr p.entry (if decide (n = 0) then 63 else 45) = _
      by_cases yes : n = 0 <;> simp [yes]
    obtain ⟨t, run, saved, loaded, finished, mem⟩ := ih u (by omega) imageU
      (frame.saved.1.trans live) newPC (frame.slot.trans regSlot) diff
      (fun j lo hi => grants j lo (by omega))
    refine ⟨t, ?_, frame.trans saved, loaded, finished, ?_⟩
    · rw [wordsTrace]
      exact steps_append front run
    · rw [mem]
      change zeroWords slot n (s.mem.writeSize .q (s.regs.r8+(s.regs.rdx-8)) 0) = _
      rw [regSlot, diff]
      rfl

end Quic.AllocSlot.X86_64
