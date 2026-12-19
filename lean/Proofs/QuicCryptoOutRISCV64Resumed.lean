import Proofs.QuicCryptoOutRISCV64Launch
import Proofs.QuicCryptoOutAfter
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Resumed (a : Invocation) (s : RAMMachine) : Prop where
  base : Base a s 92
  held : Held a s
  data : AllocBytes a.b .linuxRV a.x.arena (bytes a s)

theorem Allocated.bank (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Bank a (bytes a t) := by
  have mem : AfterAllocation .linuxRV a.b (bytes a s) (bytes a t) := h.memory
  apply k.held.bank.keep e
  intro v slot
  apply mem.stack e.geometry slot.1
  have pos := (requestLocal e).2
  unfold LocalSlot at pos
  unfold SavedSlot at slot
  omega

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Framed a t := by
  have mem : AfterAllocation .linuxRV a.b (bytes a s) (bytes a t) := h.memory
  exact ⟨k.ready.frame.1.trans h.frame,fun v away =>
    (mem.outside e.geometry away).trans (k.ready.frame.2 v away)⟩

theorem Allocated.resume (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Resumed a t := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have c := k.held
  have pc : t.regs.get? .PC = some (address (buffers a).entry 92) := by
    obtain ⟨d,_,_,_,_,_,pc⟩ := h.witness
    have ret : a.b.resume .linuxRV .alloc = continuation a.calls.alloc := (Registered.resume e.link e.located e.incoming.1 .alloc).symm
    rw [← ret] at pc
    exact pc
  have kept : Held a t := by
    refine ⟨bank,?_,?_,?_,?_,?_⟩
    · change t.regs.get? .x9 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact c.state
    · change t.regs.get? .x20 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact c.msg
    · change t.regs.get? .x19 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact c.slot
    · change t.regs.get? .x18 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact c.tls
    · change t.regs.get? .x21 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact c.count
  refine ⟨kept.base ⟨?_,frame.1⟩ ?_ frame,kept,post⟩
  · rw [e.caller,←e.entry];exact pc
  · change t.regs.get? .x2 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.ready.sp

end Quic.CryptoOut.RISCV64
