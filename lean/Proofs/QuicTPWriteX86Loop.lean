import Proofs.QuicTPWriteX86Walk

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

variable {off i : Nat}
theorem walk (e : Loaded l a) (n : Nat) (h : Moving a k ptr xs off s t i)
    (rem : i+n = xs.length) :
    ∃ u, Runs a (walkLog ptr a.b k off i n) t u ∧ Copied a k ptr xs off s u := by
  induction n generalizing i t with
  | zero =>
    rw [Nat.add_zero] at rem
    subst i
    exact finishMove h e
  | succ n ih =>
    obtain ⟨u,r,p⟩ := move e h (by omega)
    obtain ⟨w,d,c⟩ := ih p (by omega)
    exact ⟨w,by rw [walkLog];exact r.append d,c⟩

end Quic.TPWrite.X86_64
