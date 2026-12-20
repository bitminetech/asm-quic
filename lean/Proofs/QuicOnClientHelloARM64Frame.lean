import Proofs.QuicOnClientHelloARM64Fetch
import Expected.QuicOnClientHelloARM64Platform
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicOnClientHelloStack
import Proofs.QuicTPWriteARM64Bytes

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

theorem size (os : OS) (p : Buffers) : (p.code os.profile).size = 2056 := by
  cases os <;> rfl

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Arm64.State}

def Framed (a : Invocation os) (s : Arm64.State) :=
  MemoryFrame (Writable os.profile (buffers a)) a.initial.mem s.mem

theorem Framed.start (a : Invocation os) : Framed a a.initial := MemoryFrame.refl _ _

theorem Framed.extend (f : Framed a s)
    (h : MemoryFrame (Writable os.profile (buffers a)) s.mem t.mem) : Framed a t :=
  MemoryFrame.trans f h

theorem Framed.outside (f : Framed a s) (v : Address) (h : untouched os.profile (buffers a) v) :
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
  exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
    (MemoryFrame.outside f v (fun yes => yes.elim h.1 (fun w => w.elim h.2.1 (fun u => u.elim h.2.2.1 h.2.2.2))))).trans (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)

theorem Framed.text (e : Loaded load a) (f : Framed a s) :
    Text (os := os) a s.mem := by
  apply e.text
  · intro v exec
    have h := e.geometry.codeProtected exec
    exact MemoryFrame.outside f v (fun hit => hit.elim h.1 (fun w => w.elim h.2.1 (fun u => u.elim h.2.2.1 h.2.2.2)))
  · exact MemoryFrame.perm f

theorem Framed.read (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside a.b.record v n ∨ inside a.b.input v n ∨
      inside (a.b.stack os.profile) v n ∨ inside a.b.staging v n ∨
      inside a.b.session v n) : s.mem.canRead v n = true :=
  MemoryFrame.readable f _ _ (e.readable v n scope)

theorem Framed.write (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside a.b.record v n ∨ inside (a.b.scratch os.profile) v n ∨ inside a.b.staging v n ∨
      inside a.b.session v n) :
    s.mem.canWrite v n = true :=
  (MemoryFrame.writeable f _ _).trans (e.writable v n scope)

open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (subvalid written)

theorem store_at {x w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : writes os.profile a.b x 8)
    (store : t.mem = s.mem.write64 x w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) x w := by
  have fit : x.toNat + 8 ≤ 2^64 :=
    ok.elim (fun h => subvalid e.geometry.record h) (fun u =>
      u.elim (fun h => subvalid e.geometry.scratch h) (fun h =>
        h.elim (subvalid e.geometry.staging) (subvalid e.geometry.session)))
  refine ⟨f.extend ?_, by rw [store]; exact Quic.TPWrite.ARM64.store8_bytes _ _ _ fit⟩
  rw [store]
  apply MemoryFrame.word
  intro i hi
  exact ok.elim (fun h => .inl (offset_in e.geometry.record h hi))
    (fun u => .inr (u.elim (fun h => .inl (offset_in e.geometry.scratch h hi))
      (fun h => .inr (h.elim (fun hit => .inl (offset_in e.geometry.staging hit hi))
        (fun hit => .inr (offset_in e.geometry.session hit hi))))))

end Quic.OnClientHello.ARM64
