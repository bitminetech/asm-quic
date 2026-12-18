import Proofs.QuicSegmentAddX86Launch
import Proofs.QuicSegmentAddAfter


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


variable {m : Bytes} {g : Gap}

def allocatedArena (m : Bytes) (g : Gap) := (HeapAlloc.result m g.requested).after m

structure Resumed (a : Invocation os) (s : Cpu) (off : Nat) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g

theorem Allocated.bank (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Bank a (bytes t.mem) := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  intro j hj
  have cell := save_cell e j hj
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt os.profile = 40 := by cases os <;> rfl
  have len : Registered.frame os.profile = 104 := by cases os <;> rfl
  change j < 6 at hj
  have addr := (e.geometry.slot (n := 8) (d := 56+8*j) (save_position a j)
    (by rw [len];omega) (by decide) (by omega)).2.1
  unfold buffers at addr cell
  exact (mem.stack e.geometry cell.read (by omega)).trans (k.bank j hj)

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Framed a t := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  apply k.ready.frame.extend
  intro v hv
  have eq := mem.outside e.geometry (v := v) ⟨fun hit => hv (.inl hit),
    fun hit => hv (.inr (.inl hit)),fun hit => hv (.inr (.inr hit))⟩
  change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
  rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

theorem Allocated.locals (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Locals a t g := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt os.profile = 40 := by cases os <;> rfl
  have len : Registered.frame os.profile = 104 := by cases os <;> rfl
  have keep (j : Nat) (fit : j+8 ≤ 40) (al : j % 8 = 0) :
      wordAt (bytes t.mem) (frameBase a.b + BitVec.ofNat 64 j) =
      wordAt (bytes s.mem) (frameBase a.b + BitVec.ofNat 64 j) := by
    rw [frame_eq _ os]
    have slot := e.geometry.slot (v := a.b.fp os.profile + BitVec.ofNat 64 j)
      (d := j) (n := 8) rfl (by rw [len];omega) (by decide) al
    have addr := slot.2.1
    exact mem.stack e.geometry (Geometry.inStack slot.1) (by omega)
  exact ⟨(keep 16 (by decide) (by decide)).trans k.locals.successor,
    (keep 24 (by decide) (by decide)).trans k.locals.stop⟩

theorem Allocated.resume (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Resumed a t 167 m g ∧
    wordAt (bytes t.mem) (a.b.output os.profile) = BitVec.ofNat 64 (g.freshNode m) := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have pc : t.rip = (buffers a).entry + 167 := by
    obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret := return_sites e.link e.located e.incoming.1
    rw [← ret] at pc
    cases os <;> exact pc
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,post.2⟩,?_⟩,post.1⟩
  · refine ⟨⟨pc,h.live,frame⟩,?_,bank,h.ambient.trans k.ambient,
      (h.regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.out⟩
    rw [h.sp,k.ready.sp];bv_omega
  · exact (h.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.state
  · exact (h.regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.limit
  · exact (h.regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans k.position
  · exact (h.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.source
  · exact (h.regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.link
  · exact h.locals e k

end Quic.SegmentAdd.X86_64
