import Proofs.QuicPacketBuildTransfer
import Proofs.QuicPacketBuildX86InlineSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {q : Transfer} {j : MoveSite}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i pc : Nat} {base : Bytes}

structure Inline (a : Invocation os) (q : Transfer) (base : Bytes)
    (s : Cpu) (pc i n : Nat) : Prop where
  active : Active a s pc a.b.cursor
  filled : Progress a.b q base (bytes s.mem) i
  remaining : i+n = q.count
  dst : s.regs.rdi = (address (q.dst a.b) i)
  src : s.regs.rsi = (address (q.src) i)
  count : s.regs.rcx = (BitVec.ofNat 64 n)

theorem Inline.small (h : Inline a q base s pc i n) : n < 2^64 := by
  have := h.filled.room.fit
  have := h.remaining
  omega

theorem Inline.nonzero (h : Inline a q base s pc i (n+1)) :
    BitVec.ofNat 64 (n+1) ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small]
  simp

def inlineStepLog (j : MoveSite) (b : Buffers) (q : Transfer) (i : Nat) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 j.off,2,[(.read,address (q.src) i,1),(.write,address (q.dst b) i,1)]⟩]

theorem inlineStepScope (e : Loaded l a) (r : Room a.b q)
    (hi : i < q.count) : Scoped os.profile a.b (inlineStepLog j a.b q i) := by
  have g := e.geometry
  have src := r.srcByte g hi
  have dst := r.dstByte g hi
  refine Scoped.cons (g.observed (d := j.off)
    (by rw [size os];cases j <;> decide) (by decide) ?_) .empty
  intro op hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact (show reads os.profile a.b (address (q.src) i) 1 from .inl src)
  · exact (show writes os.profile a.b (address (q.dst a.b) i) 1 from .inr (.inr (.inl dst)))

def inlineExitLog (j : MoveSite) (b : Buffers) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 j.off,2,[]⟩]

theorem inlineExitScope (e : Loaded l a) : Scoped os.profile a.b (inlineExitLog j a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := j.off)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

def byteLog (j : MoveSite) (b : Buffers) (q : Transfer) (i : Nat) : Nat → List Event
  | 0 => inlineExitLog j b
  | n+1 => inlineStepLog j b q i ++ byteLog j b q (i+1) n

theorem byteLogCost (b : Buffers) (q : Transfer) (i n : Nat) :
    (byteLog j b q i n).length ≤ 7*n + 1 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [byteLog,List.length_append]
    have : (inlineStepLog j b q i).length ≤ 7 := by exact Nat.le_of_ble_eq_true rfl
    have := ih (i+1)
    omega

theorem byteLogScope (e : Loaded l a) (r : Room a.b q)
    (eq : i+n = q.count) : Scoped os.profile a.b (byteLog j a.b q i n) := by
  induction n generalizing i with
  | zero => exact inlineExitScope e
  | succ n ih =>
    rw [byteLog]
    exact (inlineStepScope (j := j) e r (by omega)).append (ih (i := i+1) (by omega))

end Quic.PacketBuild.X86_64
