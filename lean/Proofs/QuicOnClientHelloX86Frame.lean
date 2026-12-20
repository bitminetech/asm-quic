import Proofs.QuicOnClientHelloX86Fetch
import Expected.QuicOnClientHelloX86Platform
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicOnClientHelloStack
import Proofs.QuicTPWriteX86Bytes

namespace Quic.OnClientHello.X86_64

open X86
open Quic.TPRead.Registered (readsImage)
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

theorem size (os : OS) (p : Buffers) : (p.code os.profile).size = 2526 := by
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
    (f v (fun yes => yes.elim h.1 (fun w => w.elim h.2.1 (fun u => u.elim h.2.2.1 h.2.2.2))))).trans (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)

theorem Framed.text (e : Loaded load a) (f : Framed a s) :
    Text (os := os) a s.mem := by
  apply e.text
  · intro v exec
    have h := e.geometry.codeProtected exec
    exact f v (fun hit => hit.elim h.1 (fun w => w.elim h.2.1 (fun u => u.elim h.2.2.1 h.2.2.2)))

open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (subvalid written)

theorem store_at {x w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : writes os.profile a.b x 8)
    (store : t.mem = s.mem.writeSize .q x w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) x w := by
  have fit : x.toNat + 8 ≤ 2^64 :=
    ok.elim (fun h => subvalid e.geometry.record h) (fun u =>
      u.elim (fun h => subvalid e.geometry.scratch h) (fun h =>
        h.elim (subvalid e.geometry.staging) (subvalid e.geometry.session)))
  refine ⟨f.extend ?_, by rw [store]; exact Quic.TPWrite.X86_64.store8_bytes _ _ _ fit⟩
  rw [store]
  apply MemoryFrame.word
  intro i hi
  exact ok.elim (fun h => .inl (offset_in e.geometry.record h hi))
    (fun u => .inr (u.elim (fun h => .inl (offset_in e.geometry.scratch h hi))
      (fun h => .inr (h.elim (fun hit => .inl (offset_in e.geometry.staging hit hi))
        (fun hit => .inr (offset_in e.geometry.session hit hi))))))

end Quic.OnClientHello.X86_64
