import Proofs.QuicCryptoOutX86Launch
import Proofs.QuicCryptoOutAfter
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Resumed (a : Invocation os) (s : Cpu) : Prop where
  base : Base a s 104
  held : Held a s
  data : AllocBytes a.b os.profile a.x.arena (bytes s.mem)

theorem Allocated.bank (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Bank a (bytes t.mem) := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  apply k.held.bank.keep e
  intro v slot
  apply mem.stack e.geometry slot.1
  have pos := (requestLocal e).2
  unfold LocalSlot at pos
  unfold SavedSlot at slot
  have eq := e.geometry.output.2.1
  rw [show Geometry.outputAt os.profile = 24 by cases os <;> rfl,←frame_eq] at eq
  rcases slot.2 with lo|rfl <;> omega

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Framed a t := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  apply k.ready.frame.extend
  intro v hv
  have eq := mem.outside e.geometry (v := v) ⟨fun hit => hv (.inl hit),
    fun hit => hv (.inr hit)⟩
  change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
  rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

theorem Allocated.resume (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Resumed a t := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have c := k.held
  have pc : t.rip = (buffers a).entry + 104 := by
    obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret : a.b.resume os.profile .alloc = continuation a.calls.alloc := (Registered.resume e.link e.located e.incoming.1 .alloc).symm
    rw [← ret] at pc
    cases os <;> exact pc
  have kept : Held a t := by
    exact ⟨bank,
      (h.regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans c.state,
      (h.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans c.msg,
      (h.regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans c.slot,
      (h.regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans c.tls,
      h.ambient.trans c.ambient,
      (h.regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans c.r14,
      (h.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans c.r15⟩
  refine ⟨kept.base ⟨pc,h.live,frame⟩ ?_,kept,post⟩
  rw [h.sp,k.ready.sp];bv_omega

end Quic.CryptoOut.X86_64
