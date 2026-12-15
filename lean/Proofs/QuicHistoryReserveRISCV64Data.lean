import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Transfer
noncomputable section
namespace Quic.HistoryReserve.RVBody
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

variable {data next : Bytes} {dest cap i : Nat}

def recordEvents (d : Data .linuxRV) (dest i : Nat) :=
  [cpu d.key 252 [(.read,(Offset d.b.state (d.key.g.source + 24 * i)),8)],
       cpu d.key 256 [(.read,(Offset (Offset d.b.state (d.key.g.source + 24 * i)) 8),8)],
       cpu d.key 260 [(.read,(Offset (Offset d.b.state (d.key.g.source + 24 * i)) 16),8)],
       cpu d.key 264 [(.write,(Offset d.b.state (dest + 24 * i)),8)],
       cpu d.key 268 [(.write,(Offset (Offset d.b.state (dest + 24 * i)) 8),8)],
       cpu d.key 272 [(.write,(Offset (Offset d.b.state (dest + 24 * i)) 16),8)]]

set_option linter.unusedSimpArgs false

theorem ramRegs (c : Call) (s : RAMMachine) (i : Nat) (v : Address) :
    (ramPut c s i v).regs = s.regs := rfl

theorem copyData (it : Iteration c.g.d dest i data next) (h : At c data 252 s)
    (regs : Registers c s (.copying dest cap i)) :
    ∃ t, At c next 276 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (recordEvents c.g.d dest i) t := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  let a := c.g.d.key.g.source + 24 * i
  let b := dest + 24 * i
  have ha : Span c.g.d a 24 := it.src
  have hb : Span c.g.d b 24 := it.dst
  rw [← it.step]
  have sa : s.regs.get? .x23 = some (Offset c.g.d.b.state a) := src
  have sb : s.regs.get? .x5 = some (Offset c.g.d.b.state b) := dst
  obtain ⟨p₁,h₁⟩ := run252 h sa rfl (ha.take (by decide))
  obtain ⟨p₂,h₂⟩ := run256 h₁ (p := Offset c.g.d.b.state a)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,sa]) (offPlus _ _ 8) (ha.part 8 (by decide) (by decide))
  obtain ⟨p₃,h₃⟩ := run260 h₂ (p := Offset c.g.d.b.state a)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,sa]) (offPlus _ _ 16) (ha.part 16 (by decide) (by decide))
  obtain ⟨p4,h4⟩ := run264 h₃ (p := Offset c.g.d.b.state b) (x := word data a)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,sb])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs])
    rfl (hb.take (by decide))
  obtain ⟨p5,h5⟩ := run268 h4 (p := Offset c.g.d.b.state b) (x := word data (a+8))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,sb])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs])
    (offPlus _ _ 8) (hb.part 8 (by decide) (by decide))
  obtain ⟨p6,h6⟩ := run272 h5 (p := Offset c.g.d.b.state b) (x := word data (a+16))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,sb])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs])
    (offPlus _ _ 16) (hb.part 16 (by decide) (by decide))
  rw [wordNat,wordNat,wordNat] at h6
  refine ⟨_,h6,?_,p₁.cons (p₂.cons (p₃.cons (p4.cons (p5.cons p6))))⟩
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,ramRegs,r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n]

end Quic.HistoryReserve.RVBody
