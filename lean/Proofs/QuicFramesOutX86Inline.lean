import Proofs.QuicFramesOutPayloadProgress
import Proofs.QuicFramesOutX86InlineSites
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i pc : Nat} {base : Bytes}

structure Inline (a : Invocation os) (q : Quic.FramesOut.State) (base : Bytes)
    (s : Cpu) (pc i n : Nat) : Prop where
  active : Active a s pc (sizeCursor a.b q)
  filled : Progress a.b q (payloadStart a.b q) (bytes a.initial.mem) base (bytes s.mem) i
  remaining : i+n = sendCount a.b q
  dst : s.regs.rdi = (address (a.b.atByte (payloadStart a.b q)) i)
  src : s.regs.rsi = (address (sourceAt a.b q) i)
  count : s.regs.rcx = (BitVec.ofNat 64 n)

theorem Inline.small (h : Inline a q base s pc i n) : n < 2^64 := by
  have := h.filled.room.fit
  have := h.remaining
  omega

theorem Inline.nonzero (h : Inline a q base s pc i (n+1)) :
    BitVec.ofNat 64 (n+1) ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small]
  simp

def inlineStepLog (b : Buffers) (q : Quic.FramesOut.State) (i : Nat) : List Event :=
  [⟨b.entry+952,2,[(.read,address (sourceAt b q) i,1),(.write,address (b.atByte (payloadStart b q)) i,1)]⟩]

theorem inlineStepScope (e : Loaded l a) (r : PayloadRoom a.b q (payloadStart a.b q))
    (hi : i < sendCount a.b q) : Scoped os.profile a.b (inlineStepLog a.b q i) := by
  have g := e.geometry
  have src := subinside (r.src g) (inside_offset (subvalid g.state (r.src g)) (d := i) (w := 1) hi (by decide))
  have dst := subinside (r.dst g) (inside_offset (subvalid g.wire (r.dst g)) (d := i) (w := 1) hi (by decide))
  refine Scoped.cons (g.observed (d := 952)
    (by rw [size os];decide) (by decide) ?_) .empty
  intro op hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact (show reads os.profile a.b (address (sourceAt a.b q) i) 1 from .inl src)
  · exact (show writes os.profile a.b (address (a.b.atByte (payloadStart a.b q)) i) 1 from .inr (.inr (.inl dst)))

def inlineExitLog (b : Buffers) : List Event :=
  [⟨b.entry+952,2,[]⟩]

theorem inlineExitScope (e : Loaded l a) : Scoped os.profile a.b (inlineExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 952)
    (by rw [size os];decide) (by decide) noAccess) ?_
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
    (eq : i+n = sendCount a.b q) : Scoped os.profile a.b (byteLog a.b q i n) := by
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

end Quic.FramesOut.X86_64
