import Proofs.QuicStreamTellARM64LoopSites

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def progressPC (n : Nat) : Nat := if n = 0 then 524 else 508

structure Moving (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (q : Move) (len : Nat) (t : Arm64.State) (i n : Nat) : Prop where
  active : Active a t (progressPC n)
  bank : Installed os.profile a.b (copiedBytes q i m) (bytes t.mem) slots
  remaining : i+n = len
  source : reg t 1 = atByte q.src i
  dest : reg t 0 = atByte q.dst i
  count : reg t 2 = BitVec.ofNat 64 n

def iterLog (b : Buffers) (q : Move) (i : Nat) : List Event :=
  [⟨b.entry+508,4,[(.read,atByte q.src i,1)]⟩,
   ⟨b.entry+512,4,[(.write,atByte q.dst i,1)]⟩,
   ⟨b.entry+516,4,[]⟩,
   ⟨b.entry+520,4,[]⟩]

theorem iterScope (e : Loaded l a) (z : Shift a.b q len) (hit : i < len) : Scoped os.profile a.b (iterLog a.b q i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,atByte q.src i,1)) (show reads os.profile a.b (atByte q.src i) 1 from .inl (z.read g hit)))) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,atByte q.dst i,1)) (show writes os.profile a.b (atByte q.dst i) 1 from .inl (z.write g hit)))) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def shiftLog (b : Buffers) (q : Move) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => iterLog b q i ++ shiftLog b q (i+1) n

theorem shiftCost (b : Buffers) (q : Move) (i n : Nat) :
    (shiftLog b q i n).length = 4*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shiftLog,List.length_append,ih]
    have len : (iterLog b q i).length = 4 := rfl
    omega

theorem shiftScope (e : Loaded l a) (z : Shift a.b q len) (rem : i+n = len) :
    Scoped os.profile a.b (shiftLog a.b q i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [shiftLog]
    exact (iterScope e z (by omega)).append (ih (by omega))

end Quic.StreamTell.ARM64
