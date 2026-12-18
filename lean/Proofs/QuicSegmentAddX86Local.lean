import Proofs.QuicSegmentAddX86Bounds
import Proofs.QuicSegmentAddChain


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


theorem localCell (e : Loaded load a) {d : Nat} (fit : d + 8 ≤ 56) (al : d % 8 = 0) :
    Cell os.profile a.b (frameBase a.b + BitVec.ofNat 64 d) :=
  e.geometry.cell (by rw [frame_eq _ os]) (by cases os <;> change _ ≤ 104 <;> omega) al

theorem localWrite (e : Loaded load a) {d : Nat} {word : Address} {m : Bytes}
    (fit : d + 8 ≤ 56) (al : d % 8 = 0)
    (f : Framed a s) (bank : Bank a (bytes s.mem))
    (same : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (update : t.mem = s.mem.writeSize .q (frameBase a.b + BitVec.ofNat 64 d) word) :
    Framed a t ∧ Bank a (bytes t.mem) ∧
    Mirror a.b.extent (view (bytes t.mem) a.b.state) m ∧
    wordAt (bytes t.mem) (frameBase a.b + BitVec.ofNat 64 d) = word := by
  have cell := localCell e fit al
  obtain ⟨frame,eq⟩ := store_at e f (.inr (.inr cell.write)) update
  rw [eq]
  refine ⟨frame,Spill.keep bank ?_,?_,wordWritten _ _ _⟩
  · intro i hi
    apply wordPreserved
    left
    have room := save_address e i hi
    have valid : (Region.mk (frameBase a.b) 104).Valid := by
      rw [frame_eq _ os]
      have sz : Registered.frame os.profile = 104 := by cases os <;> rfl
      rw [← sz]
      exact e.geometry.frameValid
    have addr := HeapAlloc.Registered.offset_nat valid (d := d) (w := 8) (by change _ ≤ 104;omega) (by decide)
    have below := HeapAlloc.Registered.offset_nat valid (d := 56) (w := 8) (by change _ ≤ 104;decide) (by decide)
    change (frameBase a.b + BitVec.ofNat 64 d).toNat = (frameBase a.b).toNat+d at addr
    change (saveBase a.b).toNat = (frameBase a.b).toNat+56 at below
    unfold buffers at room
    omega
  · have trans : View a.b (bytes s.mem) (bytes s.mem) := fun _ _ => rfl
    have kept := (trans.stack e.geometry cell.read word).region e.geometry.state (by simp)
    exact fun i hi => (kept i hi).trans (same i hi)

end Quic.SegmentAdd.X86_64
