import Proofs.QuicOnAckDetectLink
import Proofs.QuicOnAckSampleLink
import Expected.QuicCCAckedRFCContract
import Proofs.QuicOnAckSpaceLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid submem readsImage)
open Quic.CCAcked (Apart AlignedExtent stateSize)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordPreserved written wordAt)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def growthPtr (b : Buffers) := b.connection + 2232
def sentPtr (p : Profile) (b : Buffers) := detectArg p b
def sizePtr (p : Profile) (b : Buffers) := cell p b (detectArgOffset p+8)

def underusedSlot : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 32
  | .linuxRV => 144
  | _ => 64

def underusedPtr (p : Profile) (b : Buffers) := cell p b (underusedSlot p)

def growthSlots (p : Profile) (row : Receipt) (slots : List (Nat × Address)) :=
  (detectArgOffset p+8,row.info &&& 65535)::(detectArgOffset p,row.time)::slots

def unmark (m : Bytes) (v : Address) (row : Receipt) := written m (v+16) (row.info &&& 0xfffffffff7ffffff)

def packetRow (m : Bytes) (v : Address) : Receipt :=
  ⟨wordAt m v,wordAt m (v+8),wordAt m (v+16)⟩

theorem RowData.unmarkTime {m : Bytes} {v : Address} {row : Receipt}
    (data : RowData b m v row) (g : Geometry p b) :
    wordAt (unmark m v row) (v+8) = row.time := by
  have h8 : (v+8).toNat = v.toNat+8 := offset_nat (subvalid g.state data.span)
    (d := 8) (w := 8) (by change _ ≤ 24;decide) (by decide)
  have h16 : (v+16).toNat = v.toNat+16 := offset_nat (subvalid g.state data.span)
    (d := 16) (w := 8) (by change _ ≤ 24;decide) (by decide)
  exact (wordPreserved _ _ _ _ (.inr (by omega))).trans data.time

theorem Geometry.growthHit (g : Geometry p b) : inside b.state (growthPtr b) stateSize :=
  g.connHit (d := 2232) (n := 24) (by decide) (by decide)

theorem Geometry.growthState (g : Geometry p b) : AlignedExtent (growthPtr b) stateSize :=
  ⟨g.connAligned (d := 2232) (by decide) (by decide),subvalid g.state g.growthHit⟩

theorem Geometry.growthSent (g : Geometry p b) : AlignedExtent (sentPtr p b) 8 :=
  ⟨g.cellAlign (d := detectArgOffset p) (by cases p <;> decide) (by cases p <;> decide),
   subvalid g.scratch (g.frameWord (off := detectArgOffset p) (by cases p <;> decide) (by decide))⟩

theorem Geometry.growthSize (g : Geometry p b) : AlignedExtent (sizePtr p b) 8 :=
  ⟨g.cellAlign (d := detectArgOffset p+8) (by cases p <;> decide) (by cases p <;> decide),
   subvalid g.scratch (g.frameWord (off := detectArgOffset p+8) (by cases p <;> decide) (by decide))⟩

theorem Geometry.growthUnderused (g : Geometry p b) : AlignedExtent (underusedPtr p b) 8 :=
  ⟨g.cellAlign (d := underusedSlot p) (by cases p <;> decide) (by cases p <;> decide),
   subvalid g.scratch (g.frameWord (off := underusedSlot p) (by cases p <;> decide) (by decide))⟩

theorem Geometry.growthApart (g : Geometry p b) {a : Address} {n : Nat}
    (valid : (Region.mk a n).Valid) (away : ∀ v, (Region.mk a n).Contains v → ¬ b.state.Contains v) :
    Apart (growthPtr b) stateSize a n := by
  intro i hi j hj eq
  have left := offset_in g.state g.growthHit hi
  rw [eq] at left
  exact away _ (offset_in valid (show inside ⟨a,n⟩ a n from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj) left

theorem Geometry.growthStack (g : Geometry p b) {v : Address} (hit : inside (b.scratch p) v 8) :
    Apart (growthPtr b) stateSize v 8 := by
  apply g.growthApart (subvalid g.scratch hit)
  intro x hx hs
  exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) x hs
    (submem (Geometry.scratchStack p b) (submem hit hx))

def growthBlock (p : Profile) :=
  let site := CCAckedRFC.Registered.incoming p
  site.call ++ site.continuation

theorem growthSlice (p : Profile) :
    Call.grow.offset p + (growthBlock p).length ≤ (fetchImage p).length ∧
    0 < (growthBlock p).length ∧
    ((fetchImage p).drop (Call.grow.offset p)).take (growthBlock p).length = growthBlock p := by
  cases p <;> decide +kernel

theorem growthLinked (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} (text : readsImage read b.entry (fetchImage p)) :
    CCAckedRFC.Registered.LinkedCall p (calls (Call.grow.index p)) read (growthPtr b) := by
  let load := calls (Call.grow.index p)
  obtain ⟨entry,site,_⟩ := bound (Call.grow.index p)
  have span := inside_offset g.code (growthSlice p).1 (growthSlice p).2.1
  have dist : load.linkedCall =
      load.linkedEntry - BitVec.ofNat 64 (CCAckedRFC.Registered.incoming p).distance := by
    unfold load
    rw [entry,site]
    cases p <;> rfl
  have disp := load.linkedTarget
  rw [dist] at disp
  refine ⟨dist,?_,?_⟩
  · change load.displacement = _
    bv_omega
  dsimp only
  rw [Call.grow.atCall base placed bound]
  exact ⟨subvalid g.code span,g.growthApart (subvalid g.code span)
    (fun _ src => (g.codeProtected (submem span src)).1),
    text.part (growthSlice p).1 (growthSlice p).2.2⟩

end Quic.OnAck.Registered
