import Proofs.QuicSegmentAddARM64Launch
import Proofs.QuicSegmentAddAfter


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


variable {m : Bytes} {g : Gap}

def allocatedArena (m : Bytes) (g : Gap) := (HeapAlloc.result m g.requested).after m

structure Resumed (a : Invocation os) (s : State) (off : Nat) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g

theorem Allocated.bank (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Bank a (bytes t.mem) := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  intro j hj
  have cell := save_cell e j hj
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt os.profile = 104 := by cases os <;> rfl
  have len : Registered.frame os.profile = 112 := by cases os <;> rfl
  change j < 12 at hj
  have addr := (e.geometry.slot (n := 8) (d := 0+8*j) (save_position a j)
    (by rw [len];omega) (by decide) (by omega)).2.1
  unfold buffers at addr cell
  exact (mem.stack e.geometry cell.read (by omega)).trans (k.bank j hj)

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Framed a t := by
  exact k.ready.frame.extend ⟨fun v hv => h.frame.outside v
    (fun bad => hv (.inr (bad.imp id (submem e.geometry.output.1)))),h.frame.perm,h.frame.readable⟩

theorem Allocated.resume (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Resumed a t 176 m g ∧
    wordAt (bytes t.mem) (a.b.output os.profile) = BitVec.ofNat 64 (g.freshNode m) := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have pc : t.pc = (buffers a).entry + 176 := by
    obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret := return_sites e.link e.located e.incoming.1
    rw [← ret] at pc
    cases os <;> exact pc
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,post.2⟩,?_⟩,post.1⟩
  · exact ⟨⟨pc,h.live.trans k.ready.live,frame⟩,h.sp.trans k.ready.sp,bank,
      (h.registers 19 (by decide)).trans k.out,h.vectors.trans k.vector,
      (congrArg Prod.fst h.system).trans k.thread,(congrArg Prod.snd h.system).trans k.fpsr,
      (h.registers 18 (by decide)).trans k.reserved,(h.registers 31 (by decide)).trans k.zero⟩
  · exact (h.registers 27 (by decide)).trans k.state
  · exact (h.registers 23 (by decide)).trans k.limit
  · exact (h.registers 21 (by decide)).trans k.position
  · exact (h.registers 22 (by decide)).trans k.source
  · exact (h.registers 24 (by decide)).trans k.link
  · exact ⟨(h.registers 25 (by decide)).trans k.locals.successor,
      (h.registers 26 (by decide)).trans k.locals.stop⟩

end Quic.SegmentAdd.ARM64
