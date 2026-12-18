import Proofs.QuicFrameCloseARM64DrainPlan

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

theorem drainFrame (e : Loaded load a) (h : DrainReady a s)
    {code : Address} (ok : peerCode a.b.app (packetBytes a.b (original a)) = some code)
    (value : wordAt (bytes s.mem) (a.b.peer os.profile) = code)
    {es} (w : drainWitness a s t es) :
    Control a (after a.b (original a)) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 108 ∧
      reg t 0 = 0 := by
  have c := h.held
  have inputs := drainInputs e h value
  obtain ⟨xs,plan,matchStores⟩ := memoryPlan e h inputs
  have mem : t.mem = Quic.ConnDrain.ARM64.expectedMemory s := w.2.1.2.2.1
  rw [plan] at mem
  obtain ⟨stable,bytesEq⟩ := storeFold e matchStores.safe s.mem
  have stored : bytes t.mem = applyWords (bytes s.mem) xs := by rw [mem];exact bytesEq
  have frame : Framed a t := by
    apply c.frame.extend
    rw [mem]
    exact stable
  have abi : Quic.ConnDrain.ARM64.Abi s t := w.2.1.2.2.2
  obtain ⟨⟨sp,live,_,_,keep,ambient⟩,pc,status⟩ := abi
  refine ⟨⟨frame,?_,?_,live,
    (congrArg State.vregs ambient).trans c.vector,
    (congrArg State.tpidrEl0 ambient).trans c.thread,
    (congrArg State.fpsr ambient).trans c.fpsr,
    ⟨?_,?_,?_,?_,?_,rfl⟩,sp.trans c.sp,?_,?_,?_⟩,pc.trans h.link,status⟩
  · rw [stored,afterAccepted ok]
    exact matchStores.agrees _ _ c.view
  · rw [stored]
    exact storeSpill e h matchStores.safe
  · exact (keep 18 (by decide) (by decide)).trans c.reserved.1
  · exact (keep 25 (by decide) (by decide)).trans c.reserved.2.1
  · exact (keep 26 (by decide) (by decide)).trans c.reserved.2.2.1
  · exact (keep 27 (by decide) (by decide)).trans c.reserved.2.2.2.1
  · exact (keep 28 (by decide) (by decide)).trans c.reserved.2.2.2.2.1
  · exact (keep 19 (by decide) (by decide)).trans c.state
  · exact (keep 20 (by decide) (by decide)).trans c.now
  · exact (keep 21 (by decide) (by decide)).trans c.request

end Quic.FrameClose.ARM64
