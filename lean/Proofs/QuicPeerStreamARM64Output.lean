import Proofs.QuicPeerStreamARM64Return
import Proofs.QuicPeerStreamAnswer

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {v w : Address}

theorem store_answer (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8)
    (store : t.mem = s.mem.write64 v w) :
    Framed a t ∧ bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem) v w := by
  constructor
  · apply f.extend
    rw [store]
    exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl ok) hi)
  · rw [store]
    exact store8_bytes _ _ _ (subvalid e.geometry.answer ok)

theorem Epilogue.store (e : Loaded load a) (c : Epilogue a m s)
    (ok : inside a.b.answer v 8) (frame : Framed a t)
    (eq : bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem) v w)
    (control : t.sp = s.sp ∧ t.status = s.status ∧ t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.fpsr = s.fpsr ∧ t.regs = s.regs) :
    Epilogue a m t := by
  obtain ⟨sp,live,vec,th,fp,regs⟩ := control
  refine ⟨frame,?_,?_,live.trans c.live,vec.trans c.vector,th.trans c.thread,fp.trans c.fpsr,
    ⟨by rw [regs]; exact c.reserved.1,rfl⟩,sp.trans c.sp⟩
  · rw [eq]; exact c.view.answer e.geometry ok _
  · rw [eq]
    apply c.spill.keep
    intro i hi
    exact answer_preserves e.geometry ok (save_cell e i hi).read _ _

end Quic.PeerStream.ARM64
