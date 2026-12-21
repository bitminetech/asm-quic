import Proofs.QuicFramesOutPayloadProgress
import Proofs.QuicFramesOutRISCV64InlineSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)

variable {i pc : Nat} {base : Bytes}

structure Inline (l : Load .linuxRV) (a : Invocation) (q : Quic.FramesOut.State) (base : Bytes)
    (s : RAMMachine) (pc i n : Nat) : Prop where
  active : Active l a s pc (sizeCursor a.b q)
  filled : Progress a.b q (payloadStart a.b q) (bytes a a.initial) base (bytes a s) i
  remaining : i+n = sendCount a.b q
  dst : HasWord s 10 (address (a.b.atByte (payloadStart a.b q)) i)
  src : HasWord s 11 (address (sourceAt a.b q) i)
  count : HasWord s 12 (BitVec.ofNat 64 n)

theorem Inline.small (h : Inline l a q base s pc i n) : n < 2^64 := by
  have := h.filled.room.fit
  have := h.remaining
  omega

theorem Inline.nonzero (h : Inline l a q base s pc i (n+1)) :
    BitVec.ofNat 64 (n+1) ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small]
  simp

def inlineStepLog (b : Buffers) (q : Quic.FramesOut.State) (i : Nat) : List Event :=
  [⟨address b.entry 732,fetchWidth (address b.entry 732) 732,[]⟩,
   ⟨address b.entry 734,fetchWidth (address b.entry 734) 734,[(.read,address (sourceAt b q) i,1)]⟩,
   ⟨address b.entry 738,fetchWidth (address b.entry 738) 738,[(.write,address (b.atByte (payloadStart b q)) i,1)]⟩,
   ⟨address b.entry 742,fetchWidth (address b.entry 742) 742,[]⟩,
   ⟨address b.entry 744,fetchWidth (address b.entry 744) 744,[]⟩,
   ⟨address b.entry 746,fetchWidth (address b.entry 746) 746,[]⟩,
   ⟨address b.entry 748,fetchWidth (address b.entry 748) 748,[]⟩]

theorem inlineStepScope (e : Loaded l a) (r : PayloadRoom a.b q (payloadStart a.b q))
    (hi : i < sendCount a.b q) : Scoped .linuxRV a.b (inlineStepLog a.b q i) := by
  have g := e.geometry
  have src := subinside (r.src g) (inside_offset (subvalid g.state (r.src g)) (d := i) (w := 1) hi (by decide))
  have dst := subinside (r.dst g) (inside_offset (subvalid g.wire (r.dst g)) (d := i) (w := 1) hi (by decide))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 732)
    (by change 732 + _ ≤ 1012;have := (fw 732).2;omega) (fw 732).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 734)
    (by change 734 + _ ≤ 1012;have := (fw 734).2;omega) (fw 734).1 (singleAccess
      (x := (.read,address (sourceAt a.b q) i,1)) (show reads .linuxRV a.b (address (sourceAt a.b q) i) 1 from .inl src))) ?_
  refine Scoped.cons (g.observed (d := 738)
    (by change 738 + _ ≤ 1012;have := (fw 738).2;omega) (fw 738).1 (singleAccess
      (x := (.write,address (a.b.atByte (payloadStart a.b q)) i,1)) (show writes .linuxRV a.b (address (a.b.atByte (payloadStart a.b q)) i) 1 from .inr (.inr (.inl dst))))) ?_
  refine Scoped.cons (g.observed (d := 742)
    (by change 742 + _ ≤ 1012;have := (fw 742).2;omega) (fw 742).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 744)
    (by change 744 + _ ≤ 1012;have := (fw 744).2;omega) (fw 744).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by change 746 + _ ≤ 1012;have := (fw 746).2;omega) (fw 746).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 748)
    (by change 748 + _ ≤ 1012;have := (fw 748).2;omega) (fw 748).1 noAccess) ?_
  exact .empty

def inlineExitLog (b : Buffers) : List Event :=
  [⟨address b.entry 732,fetchWidth (address b.entry 732) 732,[]⟩]

theorem inlineExitScope (e : Loaded l a) : Scoped .linuxRV a.b (inlineExitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 732)
    (by change 732 + _ ≤ 1012;have := (fw 732).2;omega) (fw 732).1 noAccess) ?_
  exact .empty

def byteLog (b : Buffers) (q : Quic.FramesOut.State) (i : Nat) : Nat → List Event
  | 0 => inlineExitLog b
  | n+1 => inlineStepLog b q i ++ byteLog b q (i+1) n

theorem byteLogCost (b : Buffers) (q : Quic.FramesOut.State) (i n : Nat) :
    (byteLog b q i n).length ≤ 7*n + 1 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [byteLog,List.length_append]
    have : (inlineStepLog b q i).length ≤ 7 := by exact Nat.le_of_ble_eq_true rfl
    have := ih (i+1)
    omega

theorem byteLogScope (e : Loaded l a) (r : PayloadRoom a.b q (payloadStart a.b q))
    (eq : i+n = sendCount a.b q) : Scoped .linuxRV a.b (byteLog a.b q i n) := by
  induction n generalizing i with
  | zero => exact inlineExitScope e
  | succ n ih =>
    rw [byteLog]
    exact (inlineStepScope e r (by omega)).append (ih (i := i+1) (by omega))

theorem byteLogSame {q' : Quic.FramesOut.State} (same : Same q q') (b : Buffers) (i n : Nat) :
    byteLog b q i n = byteLog b q' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [byteLog,inlineStepLog,sourceAt,payloadStart,offsetEnd,same.sent,same.app.length,ih]

end Quic.FramesOut.RISCV64
