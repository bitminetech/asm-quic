import Proofs.QuicCryptoOutARM64Launch
import Proofs.QuicCryptoOutAfter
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
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Resumed (a : Invocation os) (s : State) : Prop where
  base : Base a s 108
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
  omega

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Framed a t := by
  exact k.ready.frame.extend ⟨fun v hv => h.frame.outside v
    (fun bad => hv (bad.imp id (submem e.geometry.output.1))),h.frame.perm,h.frame.readable⟩

theorem Allocated.resume (e : Loaded load a) (k : InCall a s) (h : Allocated a.x.arena a s t) :
    Resumed a t := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have c := k.held
  have pc : t.pc = (buffers a).entry + 108 := by
    obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret : a.b.resume os.profile .alloc = continuation a.calls.alloc := (Registered.resume e.link e.located e.incoming.1 .alloc).symm
    rw [← ret] at pc
    cases os <;> exact pc
  have kept : Held a t := by
    exact ⟨bank,
      (h.registers 19 (by decide)).trans c.state,
      (h.registers 22 (by decide)).trans c.msg,
      (h.registers 21 (by decide)).trans c.slot,
      (h.registers 20 (by decide)).trans c.tls,
      (h.registers 23 (by decide)).trans c.count,
      h.vectors.trans c.vector,(congrArg Prod.fst h.system).trans c.thread,
      (congrArg Prod.snd h.system).trans c.fpsr,
      ⟨(h.registers 18 (by decide)).trans c.reserved.1,rfl⟩,
      (h.registers 25 (by decide)).trans c.x25,
      (h.registers 26 (by decide)).trans c.x26,
      (h.registers 27 (by decide)).trans c.x27,
      (h.registers 28 (by decide)).trans c.x28⟩
  exact ⟨kept.base ⟨pc,h.live.trans k.ready.live,frame⟩ (h.sp.trans k.ready.sp),kept,post⟩

end Quic.CryptoOut.ARM64
