import Proofs.QuicFrameNewCidEdits
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Select

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

variable {m : Bytes} {v w : Address}

theorem Epilogue.keep (c : Epilogue a m s) (e : Loaded load a)
    (ok : inside a.b.arena v 8 ∨ inside a.b.answer v 8) (w : Address) :
    Spill (saveBase a.b) (saved a) (written (bytes s.mem) v w) := by
  apply c.spill.keep
  intro i hi
  exact wordPreserved _ _ _ _ (stack_apart e.geometry ok (save_cell e i hi).read)

def storeMem (s : State) (v w : Address) := {s with mem := s.mem.write64 v w}

theorem Epilogue.store (c : Epilogue a m s) (e : Loaded load a)
    (ok : inside a.b.arena v 8 ∨ inside a.b.answer v 8) (w : Address) :
    Epilogue a (written m v w) (storeMem s v w) := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.elim (subvalid e.geometry.state) (subvalid e.geometry.answer)
  have eq : bytes (storeMem s v w).mem = written (bytes s.mem) v w :=
    store8_bytes _ _ _ fit
  have frame : Framed a (storeMem s v w) := by
    apply c.frame.extend
    exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte
      (ok.elim (fun h => .inr (.inl h)) Or.inl) hi)
  refine ⟨frame,?_,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  · rw [eq]; exact c.view.store v w
  · rw [eq]; exact c.keep e ok w

theorem Framed.arenaWrite (f : Framed a s) (e : Loaded load a) (ok : inside a.b.arena v 8) :
    s.mem.canWrite v 8 = true :=
  (MemoryFrame.writeable f _ _).trans (e.arenaWrite _ _ ok)

end Quic.FrameNewCid.ARM64
