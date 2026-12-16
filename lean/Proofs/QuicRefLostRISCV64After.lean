import Proofs.QuicRefLostRISCV64Guard
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {z : LossLink d}


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (c : StreamLoss.RVBody.Call) (start : c.g.s = s)
    (buf : c.g.d.b = streamBuffers z (buffers a) (answer a))
    (ph : c.g.physical = a.physical) (abi : StreamLoss.RVBody.ABI c t) (frameOK : StreamLoss.RVBody.Frame c t)
    (f : Handoff z a.input (packet a) (bytes a s) (answer a) w) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have ret : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  obtain ⟨pc,regs,retains⟩ := abi
  unfold StreamLoss.RVBody.Frame at frameOK
  rw [start] at regs retains
  rw [buf] at pc
  rw [start,buf,ph] at frameOK
  have cover {v : Address} (m : b.ram.Contains v ∨ (StreamLoss.RVBody.frame b).Contains v) :
      lossWrites .linuxRV (buffers a) v := by
    apply f.lift
    rcases m with m|m
    · exact .inl m
    right
    exact m
  have scope {v : Address} (m : lossWrites .linuxRV (buffers a) v) : canWrite (buffers a) v 1 := by
    refine ⟨.inl rfl,Nat.mod_one _,?_⟩
    rcases loss_mutable m with hi|hi
    · exact .inl ⟨hi.1,hi.2⟩
    · exact .inr ⟨hi.1,hi.2⟩
  have changeMem : MemoryFrame (lossWrites .linuxRV (buffers a)) (bytes a s) (bytes a t) := by
    intro q away
    have eq := frameOK (a.physical q).toNat (by
      intro v hit same
      have m := cover hit
      have inj := e.writeInjective v q 1 (scope m) 0 (by decide)
      rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at inj
      exact away ((inj (BitVec.eq_of_toNat_eq same.symm)) ▸ m))
    simp only [bytes,mappedBytesView,if_pos q.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq,mappedRead,eq]
  have protectedMem (i : Nat) (hi : a.footprint i) : s.mem[i]? = t.mem[i]? := by
    apply Eq.symm
    apply frameOK
    intro v hit same
    have apart := e.writesApart _ _ (scope (cover hit)) 0 (by decide)
    rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at apart
    exact apart (same ▸ hi)
  have saved := h.saved.childWrite e.geometry changeMem
  have wr := h.writes.trans (changeMem.weaken fun _ hit => loss_mutable hit)
  refine ⟨⟨?_,⟨?_,(fun i hi => (h.fixed.2 i hi).trans (protectedMem i hi)),h.fixed.retains.trans retains⟩,saved,wr⟩,
    pc.trans (congrArg some ret)⟩
  · exact (regs .x2 (by unfold StreamLoss.RVBody.scratch;decide)).trans h.sp
  · intro r away
    refine (h.fixed.1 r away).trans (regs r ?_).symm
    intro hit
    apply away
    simp only [StreamLoss.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide

end Quic.RefLost.RISCV64
