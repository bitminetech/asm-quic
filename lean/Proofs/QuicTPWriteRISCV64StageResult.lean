import Proofs.QuicTPWriteRISCV64Offsets

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {i : Fin 3} {x : Address} {n : Nat} {p : StagePlan}

structure StageResult (a : Invocation) (s t : RAMMachine) (i : Fin 3) (j : Nat) : Prop where
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (stageEndPC (a.b.child .integer) i)
  sp : t.regs.get? .x2 = s.regs.get? .x2
  val : t.regs.get? .x9 = s.regs.get? .x9
  cap : t.regs.get? .x19 = s.regs.get? .x19
  out : t.regs.get? .x20 = s.regs.get? .x20
  dst : t.regs.get? .x10 = some (cursor a.b j)
  stable : ∀ m, m < 112 ∨ 136 ≤ m ∧ m < 144 →
    t.mem[(slot a m).toNat]? = s.mem[(slot a m).toNat]?

theorem Segment.result (h : Segment a s i n x p) (e : Loaded l a) (z : Environment a) :
    StageResult a s (stageDone (a.b.child .integer) i p) i (n+p.material.wire.length) := by
  obtain ⟨b,g⟩ := h.entry
  obtain ⟨t,tr,_,_,_,run,_,_,_,_,_,_,pc,dst,_,mem,reg⟩ :=
    stage_equal _ _ _ _ _ _ _ g
  have eq : writerReturn p.leaf = t := by rw [writerReturn,run]
  refine ⟨h.framed,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold stageDone; rw [eq]
  · exact pc
  · exact reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [cursor_step,← show p.data.cursor = cursor a.b n from congrArg WriterSetupData.cursor h.data]
    exact dst
  · intro m hm
    obtain ⟨d,w,v,c,r⟩ := h.free e z m (by omega)
    exact mem _ d w v c r

theorem AfterLength.second {u : RAMMachine} (h : AfterLength a s key v t)
    (e : Loaded l a) (r : StageResult a t u 0 n) :
    StageStart a 1 u (lengthWord v) (cursor a.b n) := by
  refine ⟨r.frame,r.pc,r.sp.trans h.sp,by simp,by simp,?_,by simp,fun _ => r.dst⟩
  intro _
  refine TPInt.RISCV64.mappedWord (mapping a u) (temp a.b 136) (lengthWord v) ?_
  intro j hj
  change (u.mem[(a.physical (temp a.b 136 + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [← temp_step]
  change (u.mem[(slot a (136+j)).toNat]?).getD 0 = _
  rw [r.stable _ (by omega),← e.slot_step (m := 136) (by decide) (by decide) j hj,h.mem]
  unfold slot
  rw [patchWord_byte _ _ _ j hj]
  rfl

theorem AfterLength.third {u w : RAMMachine} (h : AfterLength a s key v t)
    (r : StageResult a t u 0 n) {m : Nat} (q : StageResult a u w 1 m) :
    StageStart a 2 w (smallWord v) (cursor a.b m) :=
  ⟨q.frame,q.pc,q.sp.trans (r.sp.trans h.sp),by simp,by simp,by simp,
    fun _ => q.val.trans (r.val.trans h.value),fun _ => q.dst⟩

end Quic.TPWrite.RISCV64
