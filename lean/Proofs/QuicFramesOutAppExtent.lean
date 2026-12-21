import Expected.QuicFramesOutAppCall
import Proofs.QuicAppFramesWriterArea
import Proofs.QuicFramesOutAckExtent

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


abbrev appBuf (p : Profile) (b : Buffers) (q : State) (r : Address) (targets : ApplicationTargets) :=
  applicationBuffers b q ⟨p,r,targets⟩

def appOutput (b : Buffers) (n : Nat) :=
  b.output + BitVec.ofNat 64 ((b.start+n)/8*8)

theorem appCursor (b : Buffers) (n : Nat) :
    appOutput b n + BitVec.ofNat 64 ((b.start+n)%8) = b.atByte n := by
  have split : (b.start+n)/8*8 + (b.start+n)%8 = b.start+n := by omega
  rw [appOutput,BitVec.add_assoc,← BitVec.ofNat_add,split,byteAddr];rfl

theorem Geometry.appLow (g : Geometry p b) (n : Nat) :
    b.atByte n &&& 7 = BitVec.ofNat 64 ((b.start+n)%8) := by
  rw [AppFrames.Registered.lowMask]
  have := g.aligned b.output (by simp)
  simp only [Buffers.atByte,Buffers.cursor,BitVec.toNat_add,BitVec.toNat_ofNat]
  congr 1
  omega

theorem Geometry.appHigh (g : Geometry p b) (n : Nat) :
    b.atByte n &&& (-8) = appOutput b n := by
  have split := AppFrames.Registered.splitMask (b.atByte n)
  rw [g.appLow] at split
  have eq := congrArg (fun x : Address => x - BitVec.ofNat 64 ((b.start+n)%8))
    (split.trans (appCursor b n).symm)
  simpa only [BitVec.add_sub_cancel] using eq

theorem Geometry.appOutputNat (g : Geometry p b) (fit : b.start+n ≤ 1184) :
    (appOutput b n).toNat = b.output.toNat + ((b.start+n)/8*8) :=
  offset_nat (r := ⟨b.output,1200⟩) g.tag (d := (b.start+n)/8*8) (w := 1)
    (by change _ ≤ 1200;omega) (by decide)

theorem Geometry.appAligned (g : Geometry p b) (fit : b.start+n ≤ 1184) :
    (appOutput b n).toNat % 8 = 0 := by
  rw [g.appOutputNat fit]
  have := g.aligned b.output (by simp)
  omega

theorem Geometry.appWire (g : Geometry p b) (fit : b.start+q.app.wire.length ≤ 1184) :
    let w := (appBuf p b q r targets).wire
    inside b.wire w.base w.size := by
  let n := q.app.wire.length
  change b.output.toNat ≤ (appOutput b n).toNat ∧
    (appOutput b n).toNat + ((b.start+n)%8 + (1184-(b.start+n))) ≤ b.output.toNat+1184
  rw [g.appOutputNat fit]
  unfold n
  omega

theorem appDepth (p : Profile) : AppFrames.Registered.writable p + p.stack ≤ depth p :=
  Nat.le_of_eq (Nat.add_comm _ _)

theorem Geometry.appStack (g : Geometry p b) :
    let w := (appBuf p b q r targets).stack p
    inside (b.scratch p) w.base w.size :=
  g.childSlice (appDepth p)

theorem Geometry.appStackEnd (g : Geometry p b) :
    let w := (appBuf p b q r targets).stack p
    w.base.toNat + w.size = (b.fp p).toNat := by
  change (childSP p b - BitVec.ofNat 64 (AppFrames.Registered.writable p)).toNat +
    (AppFrames.Registered.writable p + p.stack) = _
  rw [g.childBase (appDepth p)]
  exact Nat.sub_add_cancel (Nat.le_trans (appDepth p) g.childDepth)

theorem Geometry.appIn (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 0) 32 := g.sharedRegion (by decide) (by decide)

theorem Geometry.appOut (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 32) 8 := g.sharedWord (by decide)

theorem Geometry.appInOut (g : Geometry p b) :
    (appBuf p b q r targets).args.Disjoint (appBuf p b q r targets).counts := by
  intro v h k
  have stop : v.toNat < (scratchAt p b 0).toNat+32 := h.2
  have start : (scratchAt p b 32).toNat ≤ v.toNat := k.1
  rw [g.sharedNat (by decide)] at stop start
  omega

theorem Geometry.appLower (g : Geometry p b) {i n : Nat} (hi : i ≤ 88) :
    (Region.mk (scratchAt p b i) n).Disjoint ((appBuf p b q r targets).stack p) := by
  intro v h k
  have lo : (scratchAt p b i).toNat ≤ v.toNat := h.1
  rw [g.sharedNat hi] at lo
  have top := k.2
  rw [g.appStackEnd] at top
  omega

theorem Geometry.appScratch (g : Geometry p b) :
    let w := (appBuf p b q r targets).scratch p
    inside (b.scratch p) w.base w.size := by
  have h := g.appStack (r := r) (q := q) (targets := targets)
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _) h.2⟩

end Quic.FramesOut.Registered
