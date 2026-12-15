import Proofs.QuicV3ARM64Tick
import Proofs.QuicV3Geometry
import Proofs.QuicSlotARM64Integration

namespace Quic.V3.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

theorem publish {vs : List Address} (h : Published c.d.a (s.mem.read64) vs)
    (lt : vs.length < 4) (v : Address) :
    Published c.d.a ((s.mem.write64 (c.d.a.slot vs.length) v).read64) (vs ++ [v]) := by
  apply pubNext h
  · exact Slot.ARM64.word_roundtrip _ _ _
  · intro i hi
    let loc := c.d.a.slot vs.length
    have f := MemoryFrame.word (allowed := fun x => ∃ j < 8, x = atByte loc j)
      s.mem loc v (fun j hj => ⟨j,hj,rfl⟩)
    apply f.read64
    rintro j hj ⟨k,hk,eq⟩
    exact slotApart c.d lt hi k hk j hj eq.symm

end Quic.V3.ARM64
