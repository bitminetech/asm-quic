import Proofs.QuicConnFreeRISCV64Clear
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

open Quic.HeapAlloc (noBlock)

theorem stream_test (e : Loaded load a) (r : Ready a (.loop i) m s) :
    ∃ t, Runs a (streamTest (buffers a)) s t ∧ Control a m t ∧
      HasWord t 18 (BitVec.ofNat 64 i) ∧
      LoopRegs a t ∧ (if i = noBlock then t.regs.get? .PC = some (address (buffers a).entry 216) else t.regs.get? .PC = some (address (buffers a).entry 184)) := by
  have c := r.control
  have current : HasWord s 18 (BitVec.ofNat 64 i) := r.locals.1
  have small : i < 2^64 := r.locals.2.1
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := r.locals.2.2.2
  have iff_end : BitVec.ofNat 64 i = -1 ↔ i = noBlock := by
    constructor
    · intro eq
      have n := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at n
      exact n
    · rintro rfl; rfl
  have p0 := c.atPC e (off := 178) r.pc
  have r0 := one_addi e p0 (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u := regStep load.actualEntry 178 s 5 (-1)
  have p1 : At (a := a) load u 180 := r0.2
  have stop : HasWord u 5 (-1) := word_set (validReg _ (by decide)) _
  have here : HasWord u 18 (BitVec.ofNat 64 i) := current.regKeep (by decide)
  have r1 := one_branch e p1 (by decide) (lhs := 18) (rhs := 5) (target := 216)
    .eq 36 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) here stop rfl
    (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,iff_end] at r1
  have h : Control a m u := c.transport p1.frame rfl
    (c.sp.regKeep (by decide)) (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  have log : streamTest (buffers a) =
      [observe (address load.actualEntry 178) 178 s,observe (address load.actualEntry 180) 180 u] := by
    simp only [streamTest,observe,e.width,e.entry]; rfl
  rw [log]
  by_cases stop : i = noBlock
  · simp only [if_pos stop] at r1 ⊢
    exact ⟨_,r0.1.append r1.1,h.transport r1.2.frame rfl
      (jump_keeps h.sp (by decide) (by decide)) (jump_keeps h.state (by decide) (by decide))
      (jump_keeps h.conn (by decide) (by decide)),
      jump_keeps here (by decide) (by decide),
      ⟨jump_keeps (r.locals.2.2.1.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (ring.regKeep (by decide)) (by decide) (by decide)⟩,by rw [e.entry]; exact r1.2.pc⟩
  · simp only [if_neg stop] at r1 ⊢
    exact ⟨_,r0.1.append r1.1,h.transport r1.2.frame rfl
      (skip_keeps h.sp (by decide) (by decide)) (skip_keeps h.state (by decide) (by decide))
      (skip_keeps h.conn (by decide) (by decide)),
      skip_keeps here (by decide) (by decide),
      ⟨skip_keeps (r.locals.2.2.1.regKeep (by decide)) (by decide) (by decide),
        skip_keeps (ring.regKeep (by decide)) (by decide) (by decide)⟩,by rw [e.entry]; exact r1.2.pc⟩

theorem leave (e : Loaded load a) (r : Ready a (.loop noBlock) m s) :
    ∃ t, Runs a (streamTest (buffers a) ++ epilogue (buffers a) a.input.layout) s t ∧
      Done a (finish a.input.layout m) t := by
  obtain ⟨u,test,c,_,_,pc⟩ := stream_test e r
  rw [if_pos rfl] at pc
  obtain ⟨t,path,done⟩ := clear_exit e c pc
  exact ⟨t,test.append path,done⟩

end Quic.ConnFree.RISCV64
