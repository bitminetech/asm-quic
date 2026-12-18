import Proofs.QuicOnMaxStreamDataARM64Fetch
import Expected.QuicOnMaxStreamDataARM64Platform
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicOnMaxStreamDataSpace

namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

theorem size (os : OS) (p : Buffers) : (p.code os.profile).size = 100 := by
  cases os <;> rfl

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def Framed (a : Invocation os) (s : State) :=
  MemoryFrame (Writable os.profile (buffers a)) a.initial.mem s.mem

theorem Framed.start (a : Invocation os) : Framed a a.initial := MemoryFrame.refl _ _

theorem Framed.extend (f : Framed a s)
    (h : MemoryFrame (Writable os.profile (buffers a)) s.mem t.mem) : Framed a t :=
  MemoryFrame.trans f h

theorem Framed.outside (f : Framed a s) (v : Address) (h : untouched os.profile (buffers a) v) :
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
  exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
    (MemoryFrame.outside f v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2)))).trans (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)

theorem Framed.text (e : Loaded load a) (f : Framed a s) :
    Text (os := os) a s.mem := by
  apply e.text
  · intro v exec
    have h := e.geometry.codeProtected exec
    exact MemoryFrame.outside f v (fun hit => hit.elim h.1 (fun x => x.elim h.2.1 h.2.2))
  · exact MemoryFrame.perm f

theorem Framed.read (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside a.b.input v n ∨ inside a.b.arena v n ∨
      inside (a.b.stack os.profile) v n ∨ inside a.b.answer v n) : s.mem.canRead v n = true :=
  MemoryFrame.readable f _ _ (e.readable v n scope)

theorem Framed.write (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside a.b.answer v n ∨ inside a.b.arena v n ∨ inside (a.b.scratch os.profile) v n) :
    s.mem.canWrite v n = true :=
  (MemoryFrame.writeable f _ _).trans (e.writable v n scope)

end Quic.OnMaxStreamData.ARM64
