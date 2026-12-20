import Proofs.QuicStreamOutCopy
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86Tag

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def loopPC : Field → Nat
  | .resetID => 251
  | .resetCode => 301
  | .resetFinal => 351
  | .stopID => 537
  | .stopCode => 587
  | .creditID => 787
  | .creditValue => 840

def nextPC (j : Field) := loopPC j + 2

def progressPC (j : Field) (_n : Nat) := loopPC j

structure Moving {os : OS} (a : Invocation os) (base : Bytes) (start : Nat)
    (j : Field) (s : Cpu) (i n : Nat) : Prop where
  active : Active a s (progressPC j n) start
  filled : Copying os.profile a.b start j base (bytes s.mem) i
  dest : s.regs.rdi = fieldDest a.b start i
  remaining : i+n = (j.encoded a.b.q).length
  source : s.regs.rsi = fieldSource os.profile a.b j i
  count : s.regs.rcx = BitVec.ofNat 64 n

def iterLog (p : Profile) (b : Buffers) (start : Nat) (j : Field) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (loopPC j),2,[(.read,fieldSource p b j i,1),(.write,fieldDest b start i,1)]⟩]

def copyLog (p : Profile) (b : Buffers) (start : Nat) (j : Field) (i : Nat) : Nat → List Event
  | 0 => [⟨b.entry + BitVec.ofNat 64 (loopPC j),2,[]⟩]
  | n+1 => iterLog p b start j i ++ copyLog p b start j (i+1) n

theorem copyCost (p : Profile) (b : Buffers) (start : Nat) (j : Field) (i n : Nat) :
    (copyLog p b start j i n).length = 1+n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyLog,List.length_append,ih]
    have len : (iterLog p b start j i).length = 1 := rfl
    omega

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

theorem iterScope (e : Loaded l a) (reach : start + (j.encoded a.b.q).length ≤ a.b.q.room)
    (hit : i < (j.encoded a.b.q).length) :
    Scoped os.profile a.b (iterLog os.profile a.b start j i) := by
  have g := e.geometry
  unfold iterLog
  refine Scoped.cons (g.observed (d := (loopPC j))
    (by rw [size os];cases j <;> decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (fieldSource os.profile a.b j i) 1 from
      .inr (.inr (.inr (g.fieldRead hit))))
    · exact (show writes os.profile a.b (fieldDest a.b start i) 1 from .inr (.inr (.inl (g.fieldWrite reach hit))))
  exact .empty

theorem copyScope (e : Loaded l a) (reach : start + (j.encoded a.b.q).length ≤ a.b.q.room)
    (eq : i+n = (j.encoded a.b.q).length) :
    Scoped os.profile a.b (copyLog os.profile a.b start j i n) := by
  induction n generalizing i with
  | zero => exact Scoped.cons (e.geometry.observed (d := loopPC j)
      (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty
  | succ n ih =>
    rw [copyLog]
    exact (iterScope e reach (by omega)).append (ih (i := i+1) (by omega))

end Quic.StreamOut.X86_64
