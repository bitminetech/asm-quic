import Proofs.QuicStreamLostRISCV64Mark
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)
set_option linter.unusedSimpArgs false

theorem retryBlock (h : At c c.g.d.m 54 s) (g : Inputs c s)
    (fin : s.regs.get? .x13 = some c.g.d.q.fin) (flags : s.regs.get? .x5 = some c.g.d.s.flags)
    (live : c.g.d.key.reset = false) :
    ∃ t, At c c.g.d.marked 72 t ∧ Inputs c t ∧ Tracked c s (retryEvents c.g.d.key) t := by
  obtain ⟨p,hp⟩ := run54 (c.g.d.q.fin = 0) h fin Iff.rfl
  unfold retryEvents
  by_cases z : c.g.d.q.fin = 0
  · have eq : c.g.d.marked = c.g.d.m := by simp [Data.marked,StreamLost.mark,StreamLost.retryFin,z]
    simp only [if_pos z] at hp p
    rw [if_pos (show c.g.d.key.q.fin = 0 from z)]
    refine ⟨_,eq.symm ▸ hp,?_,p⟩
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags]
  simp only [if_neg z] at hp p
  rw [if_neg (show c.g.d.key.q.fin ≠ 0 from z)]
  obtain ⟨q,hq⟩ := run56 hp (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags])
  obtain ⟨r,hr⟩ := run60 (c.g.d.key.finAcked = true) hq (x := c.g.d.s.acks)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags]) (negative _)
  cases ack : c.g.d.key.finAcked with
  | true =>
    have eq : c.g.d.marked = c.g.d.m := by
      have yes : c.g.d.s.acks.getLsbD 63 = true := ack
      simp only [Data.marked,StreamLost.mark,StreamLost.retryFin,yes,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
    simp only [ack,if_true] at hr r
    refine ⟨_,eq.symm ▸ hr,?_,p.cons (q.cons r)⟩
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags]
  | false =>
    simp only [ack,Bool.false_eq_true,if_false] at hr r
    have retry : c.g.d.key.retry = true := by
      have nz : c.g.d.key.q.fin ≠ 0 := z
      unfold Public.retry
      rw [live,ack,show (c.g.d.key.q.fin != 0) = true from bne_iff_ne.mpr nz]
      rfl
    obtain ⟨_,a,b,path⟩ := markBlock hr (by constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags])
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,flags]) retry
    exact ⟨_,a,b,p.cons (q.cons (r.cons path))⟩

end Quic.StreamLoss.RVBody
