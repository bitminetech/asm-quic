import Proofs.QuicCryptoOutRISCV64TLSReply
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Recorded (a : Invocation) (t : RAMMachine) : Prop where
  base : Base a t 142
  held : Held a t
  data : Mirror a.b.extent (view (bytes a t) a.b.state) (recorded a.x)
  good : a.x.Proceed

theorem TLSReply.framed (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Framed a t := by
  have l := e.input.leases e.geometry
  exact ⟨k.frame.1.trans h.frame,fun v away =>
    (h.output.outside l k.args.good e.geometry away.1).trans (k.frame.2 v away)⟩

theorem TLSReply.resume (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Recorded a t := by
  have frame := h.framed e k
  have bank := h.bank e k
  have post := h.recordedData e k
  have c := k.held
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
  refine ⟨kept.base ⟨?_,frame.1⟩ ?_ frame,kept,post,k.args.good⟩
  · rw [e.caller,←e.entry];exact h.pc
  · change t.regs.get? .x2 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.sp

end Quic.CryptoOut.RISCV64
