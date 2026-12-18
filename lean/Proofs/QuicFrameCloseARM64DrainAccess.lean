import Proofs.QuicFrameCloseARM64DrainGrant

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem stackAccess (e : Loaded load a) (h : DrainReady a s) (i : Fin 6) :
    let v := (a.b.stackBase os.profile + BitVec.ofNat 64 (8 * i.val))
    s.mem.canRead v 8 = true ∧ s.mem.canWrite v 8 = true := by
  have inside' := inside_offset (subvalid e.geometry.scratch e.geometry.childScratch)
    (d := 8 * i.val) (w := 8) (by change 8 * i.val + 8 ≤ 48; omega) (by decide)
  have ok := subinside e.geometry.childScratch inside'
  exact ⟨Framed.read e h.held.frame _ 8 (.inr (.inr (Geometry.inStack ok))),
    Framed.write e h.held.frame _ 8 (.inr ok)⟩

theorem readConn (e : Loaded load a) (h : DrainReady a s) (d : Nat) (hd : d + 8 ≤ 2520) :
    s.mem.canRead (a.b.state + BitVec.ofNat 64 d) 8 = true :=
  Framed.read e h.held.frame _ _ (.inr (.inl (e.geometry.stateField hd)))

theorem writeConn (e : Loaded load a) (h : DrainReady a s) (d : Nat) (hd : d + 8 ≤ 2520) :
    s.mem.canWrite (a.b.state + BitVec.ofNat 64 d) 8 = true :=
  Framed.write e h.held.frame _ _ (.inl (e.geometry.stateField hd))

theorem returnAligned (e : Loaded load a) (h : DrainReady a s) :
    (reg s 30).toNat % 4 = 0 := by
  rw [h.link]
  exact ((Framed.text e h.held.frame).wrapper ⟨27, by decide⟩).1

end Quic.FrameClose.ARM64
