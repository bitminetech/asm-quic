import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64PointerOps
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

def pointerEvents (k : Public) :=
  [cpu k 44 [(.read,k.b.request,8)],
       cpu k 48 [],
       cpu k 50 [],
       cpu k 54 [(.read,(Offset (Offset k.b.state k.g.connection) 2192),8)],
       cpu k 58 [],
       cpu k 60 [],
       cpu k 64 [(.read,(Offset (Offset k.b.state k.g.connection) 2200),8)],
       cpu k 68 [],
       cpu k 70 []]

def Pointers (c : Call) (s : RAMMachine) :=
  s.regs.get? .x25 = some (c.g.d.b.state) ∧
  s.regs.get? .x9 = some (BitVec.ofNat 64 c.g.d.key.g.slots) ∧
  s.regs.get? .x18 = some (Offset c.g.d.b.state c.g.d.key.g.connection) ∧
  s.regs.get? .x5 = some (Offset c.g.d.b.state c.g.d.key.g.sent) ∧
  s.regs.get? .x19 = some (Offset c.g.d.b.state c.g.d.key.g.trailer)

theorem pointers (h : Invariant c .bounded c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte 74 t ∧ Pointers c t ∧ Route c s (pointerEvents c.g.d.key) t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.g.d.a.readByte 44 s := ⟨ready,pc⟩
  have sent := (connSpan c.g.d).part (w := 8) 2192 (by decide) (by decide)
  have cap := (connSpan c.g.d).part (w := 8) 2200 (by decide) (by decide)
  let b := Offset c.g.d.b.state c.g.d.key.g.connection
  let v := Offset c.g.d.b.state c.g.d.key.g.sent
  have adj₁ : Offset (b+2047) 145 = Offset b 2192 := by unfold Offset;bv_omega
  have adj₂ : Offset (b+2047) 153 = Offset b 2200 := by unfold Offset;bv_omega
  obtain ⟨p₀,h₀⟩ := run44 hs req rfl
  obtain ⟨p₁,h₁⟩ := run48 h₀ (y := c.g.d.b.state)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state])
  have cs : BitVec.ofNat 64 c.g.d.key.g.connection + c.g.d.b.state = b := BitVec.add_comm _ _
  obtain ⟨p₂,h₂⟩ := run50 h₁ (x := b) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,cs])
  obtain ⟨p₃,h₃⟩ := run54 h₂ (p := b+2047)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (adj₁.trans (offPlus _ _ 2192)) sent
  obtain ⟨p₄,h₄⟩ := run58 h₃ (x := BitVec.ofNat 64 c.g.d.key.g.sent) (y := c.g.d.b.state)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,sentField]) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state])
  have ss : BitVec.ofNat 64 c.g.d.key.g.sent + c.g.d.b.state = v := BitVec.add_comm _ _
  obtain ⟨p₅,h₅⟩ := run60 h₄ (x := b) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,cs])
  obtain ⟨p₆,h₆⟩ := run64 h₅ (p := b+2047)
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (adj₂.trans (offPlus _ _ 2200)) cap
  obtain ⟨p₇,h₇⟩ := run68 h₆ (x := BitVec.ofNat 64 c.g.d.key.g.cap)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,capField])
  obtain ⟨p₈,h₈⟩ := run70 h₇ (x := v)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ss]) (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  rw [adj₁] at p₃
  rw [adj₂] at p₆
  refine ⟨_,h₈,?_,p₀.cons (p₁.cons (p₂.cons (p₃.cons (p₄.cons (p₅.cons (p₆.cons (p₇.cons p₈)))))))⟩
  simp (config := {decide := true}) [Pointers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,state,slots,cs,ss]
  exact ⟨rfl,rfl,trailerAddr c.g.d⟩
end Quic.HistoryReserve.RVBody
