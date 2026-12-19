import Proofs.QuicOnCRCells
import Proofs.QuicOnCRARM64Apply
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.StreamFree.Registered (wordAt written wordPreserved subvalid)
open Quic.HeapAlloc.Registered (offset_in)
def front (b : Buffers) : List Event :=
  [⟨b.entry + 0,4,[(.read,b.request+8,8)]⟩,⟨b.entry+4,4,[(.read,b.request,8)]⟩]

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (front a.b) a.initial t ∧ Here a .start t := by
  have p0 := start e
  have r0 := site0 e p0 (by rw [e.request]; exact e.readable _ _ (.inl e.geometry.upper))
  let u1 := opf9400423 a.initial
  have p1 : At a u1 4 := by
    refine ⟨?_,e.live,p0.frame⟩
    change a.initial.pc+4 = _
    rw [e.pc]; rfl
  have req : reg u1 1 = a.b.request := e.request
  have r1 := site1 e p1 (by rw [req]; exact p1.frame.read e _ _ (.inl e.geometry.lo))
  let u2 := opf9400021 u1
  have p2 : At a u2 8 := by
    refine ⟨?_,e.live,p0.frame⟩
    change u1.pc+4 = _
    rw [p1.pc,BitVec.add_assoc]; rfl
  refine ⟨u2,?_,p2,⟨e.packet,e.output,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · simpa only [front,observe,e.request,req,List.cons_append,List.nil_append] using r0.append r1
  · change a.initial.mem.read64 (reg a.initial 1+8) = _
    rw [e.request,read_word _ _ (subvalid e.geometry.input e.geometry.upper)]
    exact a.input.stopValue e.geometry
  · change a.initial.mem.read64 (reg u1 1) = _
    rw [req,read_word _ _ (subvalid e.geometry.input e.geometry.lo)]
    exact a.input.firstValue

end Quic.OnCR.ARM64
