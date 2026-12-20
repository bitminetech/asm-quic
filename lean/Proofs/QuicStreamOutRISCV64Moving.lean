import Proofs.QuicStreamOutCopy
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64Tag

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

def loopPC : Field → Nat
  | .resetID => 162
  | .resetCode => 198
  | .resetFinal => 234
  | .stopID => 364
  | .stopCode => 400
  | .creditID => 542
  | .creditValue => 578

def nextPC (j : Field) := loopPC j + 16

def progressPC (j : Field) (n : Nat) := if n = 0 then nextPC j else loopPC j

structure Moving (l : Load .linuxRV) (a : Invocation) (base : Bytes) (start : Nat)
    (j : Field) (s : RAMMachine) (i n : Nat) : Prop where
  active : Active l a s (progressPC j n) (start + i)
  filled : Copying .linuxRV a.b start j base (bytes a s) i
  remaining : i+n = (j.encoded a.b.q).length
  source : HasWord s 12 (fieldSource .linuxRV a.b j i)
  count : HasWord s 11 (BitVec.ofNat 64 n)

def iterLog (b : Buffers) (start : Nat) (j : Field) (i : Nat) : List Event :=
  [⟨address b.entry (loopPC j),fetchWidth (address b.entry (loopPC j)) (loopPC j),[(.read,fieldSource .linuxRV b j i,1)]⟩,
   ⟨address b.entry (loopPC j + 4),fetchWidth (address b.entry (loopPC j + 4)) (loopPC j + 4),[(.write,fieldDest b start i,1)]⟩,
   ⟨address b.entry (loopPC j + 8),fetchWidth (address b.entry (loopPC j + 8)) (loopPC j + 8),[]⟩,
   ⟨address b.entry (loopPC j + 10),fetchWidth (address b.entry (loopPC j + 10)) (loopPC j + 10),[]⟩,
   ⟨address b.entry (loopPC j + 12),fetchWidth (address b.entry (loopPC j + 12)) (loopPC j + 12),[]⟩,
   ⟨address b.entry (loopPC j + 14),fetchWidth (address b.entry (loopPC j + 14)) (loopPC j + 14),[]⟩]

def copyLog (b : Buffers) (start : Nat) (j : Field) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => iterLog b start j i ++ copyLog b start j (i+1) n

theorem copyCost (b : Buffers) (start : Nat) (j : Field) (i n : Nat) :
    (copyLog b start j i n).length = 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyLog,List.length_append,ih]
    have len : (iterLog b start j i).length = 6 := rfl
    omega

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

theorem iterScope (e : Loaded l a) (reach : start + (j.encoded a.b.q).length ≤ a.b.q.room)
    (hit : i < (j.encoded a.b.q).length) :
    Scoped .linuxRV a.b (iterLog a.b start j i) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have bound (v : Nat) (hv : v ≤ 1000) : v + fetchWidth (address a.b.entry v) v ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 1040
    have := (fw v).2
    omega
  unfold iterLog
  refine Scoped.cons (g.observed (d := (loopPC j))
    (bound _ (by cases j <;> decide)) (fw _).1 (singleAccess
      (x := (.read,fieldSource .linuxRV a.b j i,1)) (show reads .linuxRV a.b (fieldSource .linuxRV a.b j i) 1 from
      .inr (.inr (.inr (g.fieldRead hit)))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 4))
    (bound _ (by cases j <;> decide)) (fw _).1 (singleAccess
      (x := (.write,fieldDest a.b start i,1)) (show writes .linuxRV a.b (fieldDest a.b start i) 1 from .inr (.inr (.inl (g.fieldWrite reach hit)))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 8))
    (bound _ (by cases j <;> decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 10))
    (bound _ (by cases j <;> decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 12))
    (bound _ (by cases j <;> decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 14))
    (bound _ (by cases j <;> decide)) (fw _).1 noAccess) ?_
  exact .empty

theorem copyScope (e : Loaded l a) (reach : start + (j.encoded a.b.q).length ≤ a.b.q.room)
    (eq : i+n = (j.encoded a.b.q).length) :
    Scoped .linuxRV a.b (copyLog a.b start j i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [copyLog]
    exact (iterScope e reach (by omega)).append (ih (i := i+1) (by omega))

end Quic.StreamOut.RISCV64
