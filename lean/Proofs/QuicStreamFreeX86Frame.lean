import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def Framed (a : Invocation os) (s : Cpu) :=
  MemoryFrame (mutableAt os.profile (buffers a)) a.initial.mem s.mem

theorem Framed.start (a : Invocation os) : Framed a a.initial := MemoryFrame.refl _ _

theorem Framed.extend (f : Framed a s)
    (h : MemoryFrame (mutableAt os.profile (buffers a)) s.mem t.mem) : Framed a t :=
  MemoryFrame.trans f h

theorem Framed.outside (f : Framed a s) (v : Address) (h : untouched os.profile (buffers a) v) :
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
  exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
    (f v (fun yes => yes.elim h.1 h.2))).trans (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)

theorem Framed.image (e : Loaded load a) (f : Framed a s) :
    readsImage s.mem.read (buffers a).entry x86Image := by
  have init := e.wrapperImage
  rw [← e.caller] at init
  have len := (sizes os (buffers a)).wrapper
  intro i hi
  have bound : i < 296 := hi
  exact (f _ (e.geometry.text .wrapper (n := i) (by omega))).trans (init i hi)

theorem code_canonical (e : Loaded load a) (off : Nat) (h : off < 296) :
    canonical ((buffers a).entry + BitVec.ofNat 64 off) = true := by
  have len := (sizes os (buffers a)).wrapper
  exact (e.codeExecutable _ (Part.member .wrapper _ _) _
    (e.geometry.site .wrapper (d := off) (by omega))).2

end Quic.StreamFree.X86_64
