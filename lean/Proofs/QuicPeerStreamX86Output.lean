import Proofs.QuicPeerStreamX86Return
import Proofs.QuicPeerStreamAnswer

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {v w : Address}

theorem store_answer (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8)
    (store : t.mem = s.mem.writeSize .q v w) :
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
    (control : t.regs.rsp = s.regs.rsp ∧ t.ms = s.ms ∧ Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s) :
    Epilogue a m t := by
  refine ⟨frame,?_,?_,control.2.1.trans c.live,control.2.2.trans c.ambient,control.1.trans c.sp⟩
  · rw [eq]; exact c.view.answer e.geometry ok _
  · rw [eq]
    apply c.spill.keep
    intro i hi
    exact answer_preserves e.geometry ok (save_cell e i hi).read _ _

end Quic.PeerStream.X86_64
