import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64ConnOps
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

attribute [local irreducible] Registered.word readLE

theorem initRing (h : Invariant c .pressure c.g.d.a.readByte s) :
    Reaches c s .ringInit (.ring 0) c.g.d.a.readByte := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,conn,base⟩ := h
  have hs : At c c.g.d.a.readByte 94 s := ⟨ready,pc⟩
  have hd := (connSpan c.g.d).part (w := 8) 2208 (by decide) (by decide)
  have ln := (connSpan c.g.d).part (w := 8) 2216 (by decide) (by decide)
  let b := Offset c.g.d.b.state c.g.d.key.g.connection
  have adj₁ : Offset (b+2047) 161 = Offset b 2208 := by unfold Offset;bv_omega
  have adj₂ : Offset (b+2047) 169 = Offset b 2216 := by unfold Offset;bv_omega
  obtain ⟨p₁,h₁⟩ := run94 hs conn
  obtain ⟨p₂,h₂⟩ := run98 h₁ (p := b+2047)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (adj₁.trans (offPlus _ _ 2208)) hd
  obtain ⟨p₃,h₃⟩ := run102 h₂ (x := b) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,conn,b])
  obtain ⟨p₄,h₄⟩ := run106 h₃ (p := b+2047)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (adj₂.trans (offPlus _ _ 2216)) ln
  obtain ⟨p₅,h₅⟩ := run110 h₄ (x := BitVec.ofNat 64 c.g.d.key.g.head)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ringHeadField])
  obtain ⟨p₆,h₆⟩ := run112 h₅ (y := Offset c.g.d.b.state c.g.d.key.g.sent)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,base])
  obtain ⟨p₇,h₇⟩ := run114 h₆ (x := c.g.d.b.state) (y := BitVec.ofNat 64 c.g.d.key.g.old)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁]) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₄])
  rw [adj₁] at p₂
  rw [adj₂] at p₄
  have path := p₁.cons (p₂.cons (p₃.cons (p₄.cons (p₅.cons (p₆.cons p₇)))))
  refine finishBlock ⟨h₇.1,h₇.2,?_⟩ path trivial
  have slot := (BitVec.add_comm _ _).trans (firstSlot c.g.d)
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,base,countField,slot]
  try rfl
end Quic.HistoryReserve.RVBody
