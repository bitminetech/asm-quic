import Proofs.QuicStreamLostRISCV64Packet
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

structure Launched (c : Call) (s : RAMMachine) : Prop where
  ready : Ready c c.g.d.marked s
  pc : s.regs.get? .PC = some c.g.d.b.target
  link : s.regs.get? .x1 = some (c.g.d.b.resume .linuxRV)
  list : s.regs.get? .x10 = some (c.g.d.b.state+128)
  input : s.regs.get? .x11 = some (c.g.d.b.arg .linuxRV)
  args : RequestOK c s

set_option linter.unusedSimpArgs false

theorem spillRegs (c : Call) (s : RAMMachine) (j : Nat) (x : Address) :
    (spill c s j x).regs = s.regs := by rfl

theorem launch (h : At c c.g.d.marked 86 s) (g : Clipped c s) :
    ∃ t, Launched c t ∧ Tracked c s (invokeEvents c.g.d.key) t := by
  obtain ⟨a,ha⟩ := run86 h g.state
  obtain ⟨b,hb⟩ := run90 (x := c.g.d.start) ha (by
    simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.first])
  obtain ⟨e,he⟩ := run92 (x := c.g.d.q.stop) hb (by
    simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,spillRegs,g.stop])
  obtain ⟨f,hf⟩ := run94 he
  obtain ⟨k,hk⟩ := run96 (x := 4) hf ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨v,hv⟩ := run98 hk
  obtain ⟨w,hw⟩ := rangeCall hv
  have arg : (frame c.g.d.b).base+112 = c.g.d.b.arg .linuxRV := argumentSlot c.g.d
  refine ⟨_,⟨hw,read_put _ _ _,?_,?_,?_,packetOK c s⟩,a.cons (b.cons (e.cons (f.cons (k.cons (v.cons w)))))⟩
  all_goals simp (config := {decide := true}) [invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,spillRegs]
  exact arg

end Quic.StreamLoss.RVBody
