import Proofs.QuicTPWriteX86CopyScope

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {off : Nat}

def copyLog (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :=
  walkLog ptr b k off 0 n

theorem copyLength (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :
    (copyLog b k ptr off n).length = 1 + 1 * n := by
  simp only [copyLog,List.length_append,List.length_cons,List.length_nil,walkLength]
  omega

theorem copyScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b (bytes s.mem) ptr xs)
    (fit : off + xs.length ≤ 88) :
    Scoped os.profile a.b (copyLog a.b k ptr off xs.length) := by
  have tail := walkScope e k wire (i := 0) (n := xs.length) (by omega) fit
  exact tail

theorem copyBytes (e : Loaded l a) (wire : FromBytes os.profile a.b (bytes s.mem) ptr xs)
    (fit : off + xs.length ≤ 88) (pc : At a s (moveBase k)) (dst : s.regs.rdi = dest a.b off)
    (src : s.regs.rsi = ptr) (count : s.regs.rcx = BitVec.ofNat 64 xs.length)
    (sp : s.regs.rsp = a.b.fp os.profile) (df : s.flags.df = false) :
    ∃ t, Runs a (copyLog a.b k ptr off xs.length) s t ∧ Copied a k ptr xs off s t := by
  have h : Moving a k ptr xs off s s 0 :=
    ⟨pc,Copying.start wire fit,dst,by simpa [source] using src,count,df,sp,rfl,fun _ _ => rfl⟩
  exact walk e xs.length h (by omega)

end Quic.TPWrite.X86_64
