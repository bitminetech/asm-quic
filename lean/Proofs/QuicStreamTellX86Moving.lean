import Proofs.QuicStreamTellX86LoopSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def progressPC (_n : Nat) : Nat := 515

structure Moving (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (q : Move) (len : Nat) (t : Cpu) (i n : Nat) : Prop where
  active : Active a t (progressPC n)
  bank : Installed os.profile a.b (copiedBytes q i m) (bytes t.mem) slots
  remaining : i+n = len
  source : t.regs.rsi = atByte q.src i
  dest : t.regs.rdi = atByte q.dst i
  count : t.regs.rcx = BitVec.ofNat 64 n

def iterLog (b : Buffers) (q : Move) (i : Nat) : List Event :=
  [⟨b.entry+515,2,[(.read,atByte q.src i,1),(.write,atByte q.dst i,1)]⟩]

theorem iterScope (e : Loaded l a) (z : Shift a.b q len) (hit : i < len) :
    Scoped os.profile a.b (iterLog a.b q i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 515) (w := 2) (by rw [size os];decide) (by decide) ?_) .empty
  intro op h
  rcases List.mem_cons.mp h with rfl|h
  · exact (.inl (z.read g hit) : reads os.profile a.b (atByte q.src i) 1)
  · cases List.mem_singleton.mp h;exact (.inl (z.write g hit) : writes os.profile a.b (atByte q.dst i) 1)

def shiftLog (b : Buffers) (q : Move) (i : Nat) : Nat → List Event
  | 0 => [⟨b.entry+515,2,[]⟩]
  | n+1 => iterLog b q i ++ shiftLog b q (i+1) n

theorem shiftCost (b : Buffers) (q : Move) (i n : Nat) :
    (shiftLog b q i n).length = n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shiftLog,List.length_append,ih]
    have len : (iterLog b q i).length = 1 := rfl
    omega

theorem shiftScope (e : Loaded l a) (z : Shift a.b q len) (rem : i+n = len) :
    Scoped os.profile a.b (shiftLog a.b q i n) := by
  induction n generalizing i with
  | zero => exact .cons (e.geometry.observed (d := 515) (w := 2) (by rw [size os];decide) (by decide) noAccess) .empty
  | succ n ih =>
    rw [shiftLog]
    exact (iterScope e z (by omega)).append (ih (by omega))

end Quic.StreamTell.X86_64
