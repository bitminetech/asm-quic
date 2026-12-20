import Proofs.QuicStreamFrameCopy
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Tag

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def loopPC : Field → Nat
  | .streamID => 344
  | .streamOffset => 368

def nextPC (j : Field) := loopPC j + 16

def progressPC (j : Field) (n : Nat) := if n = 0 then nextPC j else loopPC j

structure Moving {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (s : Arm64.State) (i n : Nat) : Prop where
  writing : Writing a fit s (progressPC j n) (partialField a.b.q fit j i)
  remaining : i+n = (j.encoded a.b.q fit).length
  source : reg s 11 = fieldSource os.profile a.b j i
  count : reg s 12 = BitVec.ofNat 64 n

def iterLog (p : Profile) (b : Buffers) (fit : representable b.q) (j : Field) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (loopPC j),4,[(.read,fieldSource p b j i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 4),4,[(.write,fieldDest b fit j i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 12),4,[]⟩]

def copyLog (p : Profile) (b : Buffers) (fit : representable b.q) (j : Field) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => iterLog p b fit j i ++ copyLog p b fit j (i+1) n

theorem copyCost (p : Profile) (b : Buffers) (fit : representable b.q) (j : Field) (i n : Nat) :
    (copyLog p b fit j i n).length = 4*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyLog,List.length_append,ih]
    have len : (iterLog p b fit j i).length = 4 := rfl
    omega

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

theorem iterScope (e : Loaded l a) (reach : reachesReader a.b.q fit)
    (hit : i < (j.encoded a.b.q fit).length) :
    Scoped os.profile a.b (iterLog os.profile a.b fit j i) := by
  have g := e.geometry
  unfold iterLog
  refine Scoped.cons (g.observed (d := (loopPC j))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,fieldSource os.profile a.b j i,1)) (show reads os.profile a.b (fieldSource os.profile a.b j i) 1 from
      .inr (.inr (.inr (.inr (g.fieldRead hit))))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 4))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.write,fieldDest a.b fit j i,1)) (show writes os.profile a.b (fieldDest a.b fit j i) 1 from .inr (.inl (g.fieldWrite reach hit))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 8))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 12))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem copyScope (e : Loaded l a) (reach : reachesReader a.b.q fit)
    (eq : i+n = (j.encoded a.b.q fit).length) :
    Scoped os.profile a.b (copyLog os.profile a.b fit j i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [copyLog]
    exact (iterScope e reach (by omega)).append (ih (i := i+1) (by omega))

end Quic.StreamFrame.ARM64
