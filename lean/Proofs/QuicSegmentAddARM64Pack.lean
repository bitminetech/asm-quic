import Proofs.QuicSegmentAddARM64Choose
import Proofs.QuicSegmentAddARM64Allocate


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


variable {m : Bytes} {g : Gap} {ns : List Nat}

theorem requestAddr (b : Buffers) : b.request os.profile = frameBase b + 96 := by
  cases os <;> rfl

theorem outputAddr (b : Buffers) : b.output os.profile = frameBase b + 104 := by
  rw [Buffers.output,requestAddr,BitVec.add_assoc];rfl

theorem lengthWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start = BitVec.ofNat 64 g.length := by
  have w := congrArg (BitVec.ofNat 64) (show g.stop = g.length + g.start by unfold Gap.length;omega)
  rw [BitVec.ofNat_add] at w
  rw [w,BitVec.add_sub_cancel]

theorem requestWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start + 24 = BitVec.ofNat 64 g.requested := by
  rw [lengthWord lt,Gap.requested,Nat.add_comm,BitVec.ofNat_add];rfl

structure Locals (a : Invocation os) (s : State) (g : Gap) : Prop where
  successor : reg s 25 = BitVec.ofNat 64 g.successor
  stop : reg s 26 = BitVec.ofNat 64 g.stop

structure Packed (a : Invocation os) (s : State) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s 160 m g.start g.link
  locals : Locals a s g
  stage : Staged os.profile a.b (bytes s.mem) m g

theorem makeStage (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (p : Pending a.x ns g) (same : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (rq : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 g.requested) :
    Staged os.profile a.b (bytes s.mem) m g := by
  obtain ⟨v⟩ := e.input.valid
  have hi := v.limit
  have le := p.stop
  unfold StreamRead.streamLimit at hi
  exact ⟨by rw [e.input.extent];exact ⟨c.heap⟩,same,rq,by unfold Gap.requested Gap.length;omega⟩

theorem requestEffects (e : Loaded load a) (bank : Bank a (bytes s.mem))
    (same : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) {w : Address}
    (eq : bytes t.mem = written (bytes s.mem) (a.b.request os.profile) w) :
    Bank a (bytes t.mem) ∧ Mirror a.b.extent (view (bytes t.mem) a.b.state) m ∧
    wordAt (bytes t.mem) (a.b.request os.profile) = w := by
  rw [eq]
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · intro i hi
    rw [wordPreserved]
    · exact bank i hi
    right
    have addr := save_address e i hi
    change i < 12 at hi
    rw [addr,e.geometry.request.2.1]
    have delta : Geometry.requestAt os.profile = 96 := by cases os <;> rfl
    have base : saveBase (buffers a) = a.b.fp os.profile := by
      unfold saveBase;rw [show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _];exact frame_eq a.b os
    rw [base,delta];omega
  · have v : View a.b (bytes s.mem) (bytes s.mem) := fun _ _ => rfl
    have kept := (v.stack e.geometry (Geometry.inStack e.geometry.request.1) w).region e.geometry.state (by simp)
    exact fun i hi => (kept i hi).trans (same i hi)

end Quic.SegmentAdd.ARM64
