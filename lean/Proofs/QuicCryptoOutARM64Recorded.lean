import Proofs.QuicCryptoOutARM64TLSReply
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Recorded (a : Invocation os) (t : State) : Prop where
  base : Base a t 176
  held : Held a t
  data : Mirror a.b.extent (view (bytes t.mem) a.b.state) (recorded a.x)
  good : a.x.Proceed

theorem TLSReply.framed (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Framed a t := by
  have l := e.input.leases e.geometry
  apply k.frame.extend
  refine ⟨?_,congrFun h.perm,h.readable⟩
  intro v hv
  have eq := h.output.outside l k.args.good e.geometry (v := v) (fun hit => hv (.inl hit))
  change Quic.StreamAdvance.ARM64.bytes t.mem v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat at eq
  rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

theorem TLSReply.resume (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Recorded a t := by
  have frame := h.framed e k
  have bank := h.bank e k
  have post := h.recordedData e k
  have c := k.held
  have kept : Held a t := by
    exact ⟨bank,
      (h.regs 19 (by decide)).trans c.state,
      (h.regs 22 (by decide)).trans c.msg,
      (h.regs 21 (by decide)).trans c.slot,
      (h.regs 20 (by decide)).trans c.tls,
      (h.regs 23 (by decide)).trans c.count,
      (congrArg State.vregs h.core).trans c.vector,(congrArg State.tpidrEl0 h.core).trans c.thread,
      (congrArg State.fpsr h.core).trans c.fpsr,
      ⟨(h.regs 18 (by decide)).trans c.reserved.1,rfl⟩,
      (h.regs 25 (by decide)).trans c.x25,
      (h.regs 26 (by decide)).trans c.x26,
      (h.regs 27 (by decide)).trans c.x27,
      (h.regs 28 (by decide)).trans c.x28⟩
  exact ⟨kept.base ⟨h.pc,h.live,frame⟩ (h.sp.trans k.sp),kept,post,k.args.good⟩

end Quic.CryptoOut.ARM64
