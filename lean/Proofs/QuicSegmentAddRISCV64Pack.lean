import Proofs.QuicSegmentAddRISCV64Choose
import Proofs.QuicSegmentAddRISCV64Allocate


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m : Bytes} {g : Gap} {ns : List Nat}

theorem requestAddr (b : Buffers) : b.request .linuxRV = frameBase b + 112 := by
  rfl

theorem outputAddr (b : Buffers) : b.output .linuxRV = frameBase b + 120 := by
  rw [Buffers.output,requestAddr,BitVec.add_assoc];rfl

theorem lengthWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start = BitVec.ofNat 64 g.length := by
  have w := congrArg (BitVec.ofNat 64) (show g.stop = g.length + g.start by unfold Gap.length;omega)
  rw [BitVec.ofNat_add] at w
  rw [w,BitVec.add_sub_cancel]

theorem requestWord (lt : g.start < g.stop) :
    BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start + 24 = BitVec.ofNat 64 g.requested := by
  rw [lengthWord lt,Gap.requested,Nat.add_comm,BitVec.ofNat_add];rfl

structure Locals (a : Invocation) (s : RAMMachine) (g : Gap) : Prop where
  successor : HasWord s 23 (BitVec.ofNat 64 g.successor)
  stop : HasWord s 24 (BitVec.ofNat 64 g.stop)

structure Packed (a : Invocation) (s : RAMMachine) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s 126 m g.start g.link
  locals : Locals a s g
  stage : Staged .linuxRV a.b (bytes a s) m g

theorem makeStage (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (p : Pending a.x ns g) (same : Mirror a.b.extent (view (bytes a s) a.b.state) m)
    (rq : wordAt (bytes a s) (a.b.request .linuxRV) = BitVec.ofNat 64 g.requested) :
    Staged .linuxRV a.b (bytes a s) m g := by
  obtain ⟨v⟩ := e.input.valid
  have hi := v.limit
  have le := p.stop
  unfold StreamRead.streamLimit at hi
  exact ⟨by rw [e.input.extent];exact ⟨c.heap⟩,same,rq,by unfold Gap.requested Gap.length;omega⟩

theorem requestEffects (e : Loaded load a) (bank : Bank a (bytes a s))
    (same : Mirror a.b.extent (view (bytes a s) a.b.state) m) {w : Address}
    (eq : bytes a t = written (bytes a s) (a.b.request .linuxRV) w) :
    Bank a (bytes a t) ∧ Mirror a.b.extent (view (bytes a t) a.b.state) m ∧
    wordAt (bytes a t) (a.b.request .linuxRV) = w := by
  rw [eq]
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · intro i hi
    rw [wordPreserved]
    · exact bank i hi
    right
    have addr := save_address e i hi
    change i < 13 at hi
    rw [addr,e.geometry.request.2.1]
    have delta : Geometry.requestAt .linuxRV = 112 := by rfl
    have base : saveBase (buffers a) = a.b.fp .linuxRV := by
      rfl
    rw [base,delta];omega
  · have v : View a.b (bytes a s) (bytes a s) := fun _ _ => rfl
    have kept := (v.stack e.geometry (Geometry.inStack e.geometry.request.1) w).region e.geometry.state (by simp)
    exact fun i hi => (kept i hi).trans (same i hi)

end Quic.SegmentAdd.RISCV64
