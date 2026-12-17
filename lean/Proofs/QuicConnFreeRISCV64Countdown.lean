import Proofs.QuicConnFreeRISCV64Wipe
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem advance (e : Loaded load a) (c : Control a m s) (ok : i < 3)
    (cursor : Cursor a s i) (pc : s.regs.get? .PC = some (address (buffers a).entry 160)) :
    ∃ t, Runs a ((spaceEnd (buffers a) a.input.layout i).drop 2) s t ∧
      Ready a (afterSpace i) m t := by
  have values : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have shift : ptr (buffers a) (a.input.layout.space i) + 496 =
      ptr (buffers a) (a.input.layout.space (i + 1)) := by
    rw [show a.input.layout.space (i+1) = a.input.layout.space i + 496 by unfold Layout.space; omega]
    exact ptr_add _ _ 496
  have p0 := c.atPC e (off := 160) pc
  have r0 := one_addi e p0 (by decide) (src := 18) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ cursor.1 496 rfl
  change ptr (buffers a) (a.input.layout.space i) + sign_extend (m := 64) (496 : BitVec 12) = _ at shift
  rw [shift] at r0
  let u1 := regStep load.actualEntry 160 s 18 (ptr (buffers a) (a.input.layout.space (i+1)))
  have p1 : At (a := a) load u1 164 := r0.2
  have field : HasWord u1 18 (ptr (buffers a) (a.input.layout.space (i+1))) :=
    word_set (validReg _ (by decide)) _
  have counter : HasWord u1 19 (BitVec.ofNat 64 (3 - i)) := cursor.2.1.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 19) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ counter (-1) rfl
  have dec : BitVec.ofNat 64 (3 - i) + sign_extend (m := 64) (-1 : BitVec 12) =
      BitVec.ofNat 64 (3 - (i+1)) := by rcases values with rfl|rfl|rfl <;> decide +kernel
  rw [dec] at r1
  let u2 := regStep load.actualEntry 164 u1 19 (BitVec.ofNat 64 (3 - (i+1)))
  have p2 : At (a := a) load u2 166 := r1.2
  have ctl : Control a m u2 := c.transport p2.frame rfl
    ((c.sp.regKeep (by decide)).regKeep (by decide)) ((c.state.regKeep (by decide)).regKeep (by decide))
    ((c.conn.regKeep (by decide)).regKeep (by decide))
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := cursor.2.2
  have next : Cursor a u2 (i+1) := ⟨field.regKeep (by decide),word_set (validReg _ (by decide)) _,
    (ring.regKeep (by decide)).regKeep (by decide)⟩
  have r2 := one_branch e p2 (by decide) (lhs := 19) (rhs := 0) (target := 124)
    .ne (-42) _ 0 (.inr (validReg _ (by decide))) (.inl rfl) next.2.1 rfl rfl
    (pc_relative _ _ (by rfl)) (by decide)
  have test : (BitVec.ofNat 64 (3 - (i+1)) ≠ 0) ↔ i+1 < 3 := by
    rcases values with rfl|rfl|rfl <;> decide +kernel
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test] at r2
  have log : (spaceEnd (buffers a) a.input.layout i).drop 2 =
      [observe (address load.actualEntry 160) 160 s, observe (address load.actualEntry 164) 164 u1,
       observe (address load.actualEntry 166) 166 u2] := by
    simp only [spaceEnd,observe,e.width,e.entry]
    rfl
  rw [log]
  unfold afterSpace
  by_cases again : i+1 < 3
  · simp only [if_pos again] at r2 ⊢
    refine ⟨_,r0.1.append (r1.1.append r2.1),ctl.transport r2.2.frame rfl ?_ ?_ ?_,?_,?_⟩
    · exact jump_keeps ctl.sp (by decide) (by decide)
    · exact jump_keeps ctl.state (by decide) (by decide)
    · exact jump_keeps ctl.conn (by decide) (by decide)
    · unfold position; rw [e.entry]; exact r2.2.pc
    · exact ⟨jump_keeps next.1 (by decide) (by decide),jump_keeps next.2.1 (by decide) (by decide),
        jump_keeps next.2.2 (by decide) (by decide)⟩
  · simp only [if_neg again] at r2 ⊢
    refine ⟨_,r0.1.append (r1.1.append r2.1),ctl.transport r2.2.frame rfl ?_ ?_ ?_,?_,?_⟩
    · exact skip_keeps ctl.sp (by decide) (by decide)
    · exact skip_keeps ctl.state (by decide) (by decide)
    · exact skip_keeps ctl.conn (by decide) (by decide)
    · unfold position; rw [e.entry]; exact r2.2.pc
    · have n := next.2.1
      rw [show 3 - (i+1) = 0 by omega] at n
      exact ⟨skip_keeps n (by decide) (by decide),skip_keeps next.2.2 (by decide) (by decide)⟩

theorem clear_space (e : Loaded load a) (c : Ready a (.clear i) m s) (ok : i < 3) :
    ∃ t, Runs a (spaceEnd (buffers a) a.input.layout i) s t ∧
      Ready a (afterSpace i) (resetSpace a.input.layout i m) t := by
  obtain ⟨u,r0,c0,pc0,x⟩ := wipe_tx e c.control ok c.locals c.pc
  obtain ⟨v,r1,c1,pc1,y⟩ := wipe_rx e c0 ok x pc0
  obtain ⟨t,r2,done⟩ := advance e c1 ok y pc1
  exact ⟨t,r0.append (r1.append r2),done⟩

end Quic.ConnFree.RISCV64
