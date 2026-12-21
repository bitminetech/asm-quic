import Proofs.QuicStreamTellRISCV64LoopSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def progressPC (n : Nat) : Nat := if n = 0 then 416 else 400

structure Moving (l : Load .linuxRV) (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (q : Move) (len : Nat) (t : RAMMachine) (i n : Nat) : Prop where
  active : Active l a t (progressPC n)
  bank : Installed .linuxRV a.b (copiedBytes q i m) (bytes a t) slots
  remaining : i+n = len
  source : HasWord t 11 (atByte q.src i)
  dest : HasWord t 10 (atByte q.dst i)
  count : HasWord t 12 (BitVec.ofNat 64 n)

def iterLog (b : Buffers) (q : Move) (i : Nat) : List Event :=
  [⟨address b.entry 400,fetchWidth (address b.entry 400) 400,[(.read,atByte q.src i,1)]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[(.write,atByte q.dst i,1)]⟩,
   ⟨address b.entry 408,fetchWidth (address b.entry 408) 408,[]⟩,
   ⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 412,fetchWidth (address b.entry 412) 412,[]⟩,
   ⟨address b.entry 414,fetchWidth (address b.entry 414) 414,[]⟩]

theorem iterScope (e : Loaded l a) (z : Shift a.b q len) (hit : i < len) : Scoped .linuxRV a.b (iterLog a.b q i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 400)
    (by change 400 + _ ≤ 900;have := (fw 400).2;omega) (fw 400).1 (singleAccess
      (x := (.read,atByte q.src i,1)) (show reads .linuxRV a.b (atByte q.src i) 1 from .inl (z.read g hit)))) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 900;have := (fw 404).2;omega) (fw 404).1 (singleAccess
      (x := (.write,atByte q.dst i,1)) (show writes .linuxRV a.b (atByte q.dst i) 1 from .inl (z.write g hit)))) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by change 408 + _ ≤ 900;have := (fw 408).2;omega) (fw 408).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 410)
    (by change 410 + _ ≤ 900;have := (fw 410).2;omega) (fw 410).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by change 412 + _ ≤ 900;have := (fw 412).2;omega) (fw 412).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by change 414 + _ ≤ 900;have := (fw 414).2;omega) (fw 414).1 noAccess) ?_
  exact .empty

def shiftLog (b : Buffers) (q : Move) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => iterLog b q i ++ shiftLog b q (i+1) n

theorem shiftCost (b : Buffers) (q : Move) (i n : Nat) :
    (shiftLog b q i n).length = 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shiftLog,List.length_append,ih]
    have len : (iterLog b q i).length = 6 := rfl
    omega

theorem shiftScope (e : Loaded l a) (z : Shift a.b q len) (rem : i+n = len) :
    Scoped .linuxRV a.b (shiftLog a.b q i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [shiftLog]
    exact (iterScope e z (by omega)).append (ih (by omega))

end Quic.StreamTell.RISCV64
