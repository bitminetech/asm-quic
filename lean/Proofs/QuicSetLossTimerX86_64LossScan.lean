import Expected.QuicSetLossTimerX86_64LossScan
import Proofs.QuicSetLossTimerX86_64LossIteration

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart Event)
open Quic.PTOPeriod.X86_64 (address)

set_option maxRecDepth 4096

private theorem append {base : Val} {s u t : Cpu} {head tail : List Event}
    (start : LinkedFetched base s head u) (to : LinkedFetched base u tail t) :
    LinkedFetched base s (head ++ tail) t := by
  induction start with
  | done => exact to
  | timer head _ ih => rw [List.append_assoc]; exact .timer head (ih to)
  | space head _ ih => rw [List.append_assoc]; exact .space head (ih to)

private structure Part (base : Val) (s u : Cpu) (index : Fin 3) (trace : List Event) : Prop where
  steps : LinkedFetched base s trace u
  bounded : 19 ≤ trace.length ∧ trace.length ≤ 20
  loc : u.rip = base + (if index.val < 2 then 27 else 78)
  live : u.ms = none
  rsp : u.regs.rsp = s.regs.rsp
  conn : u.regs.rbx = s.regs.rbx
  next : u.regs.rbp = BitVec.ofNat 64 (index.val + 1)
  candidate : u.regs.r12 = earlier
    (s.mem.readSize .q (lossSlot s.regs.rbx (BitVec.ofNat 64 index.val))) s.regs.r12
  kept : Quic.PTOPeriod.X86_64.ambient u = Quic.PTOPeriod.X86_64.ambient s
  frame : ∀ a n, apart a n (s.regs.rsp - 8) 24 →
    ∀ i, i < n → u.mem.read (address a i) = s.mem.read (address a i)

private theorem part (base : Val) (original s : Cpu) (e : LossScanEntry base original)
    (lookup : LookupEntry base false s) (index : Fin 3)
    (ix : s.regs.rbp = BitVec.ofNat 64 index.val)
    (stack : s.regs.rsp = original.regs.rsp) (conn : s.regs.rbx = original.regs.rbx) :
    ∃ trace u, Part base s u index trace := by
  have frame : apart (lossAddress s) 8 (s.regs.rsp - 8) 24 := by
    unfold lossAddress
    rw [ix, conn, stack]
    exact e.readFrame index
  obtain ⟨trace, u, run, steps, loc, live, rsp, rb, next, chosen, mem, kept⟩ :=
    loss_iteration_with_ambient base s ⟨lookup, frame, e.branch, e.again⟩
  have nextIndex : s.regs.rbp + 1 = BitVec.ofNat 64 (index.val + 1) := by
    rw [ix, BitVec.ofNat_add]
    rfl
  have decision : (s.regs.rbp + 1 : Val).toNat < 3 ↔ index.val < 2 := by
    rw [nextIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := index.isLt; omega)]
    omega
  refine ⟨trace, u, ⟨run, ?_, ?_, live, rsp, rb, next.trans nextIndex, ?_, kept, ?_⟩⟩
  · rw [steps]
    split <;> decide
  · rw [loc]
    by_cases more : index.val < 2
    · rw [if_pos (decision.mpr more), if_pos more]
    · rw [if_neg (fun yes => more (decision.mp yes)), if_neg more]
  · unfold lossAddress at chosen
    rw [ix] at chosen
    exact chosen
  · intro a n frame i bounded
    rw [mem]
    exact afterLookup_frame base s a n frame i bounded

private theorem nextLookup {base : Val} {s u : Cpu} {i : Fin 3} {trace : List Event}
    (prior : LookupEntry base false s) (h : Part base s u i trace) (more : i.val < 2) :
    LookupEntry base false u := by
  refine ⟨h.live, ?_, ?_, ?_, ?_, ?_, ?_, prior.target, prior.continuation⟩
  · rw [h.loc, if_pos more]
    rfl
  · rw [← prior.timerImage]
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h.frame base image.length prior.timerFrame j (List.mem_range.mp hj))
  · rw [← prior.leafImage]
    unfold Quic.Space.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h.frame (spaceBase base) 22 prior.leafFrame j (List.mem_range.mp hj))
  · rw [h.rsp]
    exact prior.timerFrame
  · rw [h.rsp]
    exact prior.leafFrame
  · unfold Quic.Space.Registered.validIndex
    rw [h.next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem stableLoss {base : Val} {s u original : Cpu} {i : Fin 3} {trace : List Event}
    (orig : LossScanEntry base original) (h : Part base s u i trace)
    (stack : s.regs.rsp = original.regs.rsp) (j : Fin 3) :
    u.mem.readSize .q (lossSlot original.regs.rbx (BitVec.ofNat 64 j.val)) =
      s.mem.readSize .q (lossSlot original.regs.rbx (BitVec.ofNat 64 j.val)) := by
  apply Mem.readN_congr
  apply h.frame
  rw [stack]
  exact orig.readFrame j

theorem loss_scan_with_ambient :
  ∀ base s, LossScanEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ 57 ≤ trace.length ∧ trace.length ≤ 60 ∧
      t.rip = base + 78 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r12 = scanMinimum s ∧
      (∀ a n, apart a n (s.regs.rsp - 8) 24 → ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i)) ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s e
  obtain ⟨a, u, h0⟩ := part base s s e e.toLookupEntry 0 e.firstIndex rfl rfl
  have e1 := nextLookup e.toLookupEntry h0 (by decide)
  obtain ⟨b, v, h1⟩ := part base s u e e1 1 h0.next h0.rsp h0.conn
  have e2 := nextLookup e1 h1 (by decide)
  obtain ⟨c, t, h2⟩ := part base s v e e2 2 h1.next (h1.rsp.trans h0.rsp) (h1.conn.trans h0.conn)
  refine ⟨a ++ b ++ c, t, append (append h0.steps h1.steps) h2.steps, ?_, ?_, ?_, h2.live,
    h2.rsp.trans (h1.rsp.trans h0.rsp), h2.conn.trans (h1.conn.trans h0.conn), h2.next, ?_, ?_, h2.kept.trans (h1.kept.trans h0.kept)⟩
  · simp only [List.length_append]
    have := h0.bounded.1
    have := h1.bounded.1
    have := h2.bounded.1
    omega
  · simp only [List.length_append]
    have := h0.bounded.2
    have := h1.bounded.2
    have := h2.bounded.2
    omega
  · exact h2.loc
  · have one := stableLoss e h0 rfl 1
    have twoU := stableLoss e h0 rfl 2
    have twoV := stableLoss e h1 h0.rsp 2
    rw [h2.candidate, h1.candidate, h0.candidate, h1.conn, h0.conn, e.initialMinimum]
    change earlier (v.mem.readSize .q (lossSlot s.regs.rbx (BitVec.ofNat 64 (2 : Fin 3).val)))
      (earlier (u.mem.readSize .q (lossSlot s.regs.rbx (BitVec.ofNat 64 (1 : Fin 3).val))) _) = _
    rw [one, twoV, twoU]
    rfl
  · intro p n disjoint i hi
    have d1 : apart p n (u.regs.rsp - 8) 24 := by rw [h0.rsp]; exact disjoint
    have d2 : apart p n (v.regs.rsp - 8) 24 := by rw [h1.rsp, h0.rsp]; exact disjoint
    exact (h2.frame p n d2 i hi).trans
      ((h1.frame p n d1 i hi).trans (h0.frame p n disjoint i hi))

theorem loss_scan_equal : LossScanExpected := by
  intro base s entry
  obtain ⟨trace, t, run, lower, upper, pc, alive, sp, conn, index, value, frame, _⟩ := loss_scan_with_ambient base s entry
  refine ⟨trace, t, run, lower, upper, pc, alive, sp, conn, index, value, ?_⟩
  intro a outside
  simpa only [address, BitVec.add_zero] using frame a 1 outside 0 (by decide)

end Quic.SetLossTimer.X86_64
