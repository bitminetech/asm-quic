import Proofs.QuicOnMaxStreamDataX86Fetch
import Expected.QuicOnMaxStreamDataX86Platform
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicOnMaxStreamDataSpace

namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

theorem size (os : OS) (p : Buffers) : (p.code os.profile).size = 51 := by
  cases os <;> rfl

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def Framed (a : Invocation os) (s : Cpu) :=
  MemoryFrame (Writable os.profile (buffers a)) a.initial.mem s.mem

theorem Framed.start (a : Invocation os) : Framed a a.initial := MemoryFrame.refl _ _

theorem Framed.extend (f : Framed a s)
    (h : MemoryFrame (Writable os.profile (buffers a)) s.mem t.mem) : Framed a t :=
  MemoryFrame.trans f h

theorem Framed.outside (f : Framed a s) (v : Address) (h : untouched os.profile (buffers a) v) :
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
  exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
    (f v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2)))).trans (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)

theorem Framed.text (e : Loaded load a) (f : Framed a s) :
    Text (os := os) a s.mem := by
  apply e.text
  · intro v exec
    have h := e.geometry.codeProtected exec
    exact f v (fun hit => hit.elim h.1 (fun x => x.elim h.2.1 h.2.2))

end Quic.OnMaxStreamData.X86_64
