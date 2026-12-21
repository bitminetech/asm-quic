import Proofs.QuicFramesOutARM64InlineWalk
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

def wordExitLog (b : Buffers) : List Event :=
  [⟨b.entry+860,4,[]⟩,
   ⟨b.entry+864,4,[]⟩]

theorem wordExitScope (e : Loaded l a) : Scoped os.profile a.b (wordExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 864)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem inlineWordScope (e : Loaded l a) (r : PayloadRoom a.b q (payloadStart a.b q))
    (hi : i+8 ≤ sendCount a.b q) : Scoped os.profile a.b (inlineWordLog a.b q i) := by
  have g := e.geometry
  have src := subinside (r.src g) (inside_offset (subvalid g.state (r.src g)) hi (by decide))
  have dst := subinside (r.dst g) (inside_offset (subvalid g.wire (r.dst g)) hi (by decide))
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 864)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 868)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,address (sourceAt a.b q) i,8)) (show reads os.profile a.b (address (sourceAt a.b q) i) 8 from .inl src))) ?_
  refine Scoped.cons (g.observed (d := 872)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,address (a.b.atByte (payloadStart a.b q)) i,8)) (show writes os.profile a.b (address (a.b.atByte (payloadStart a.b q)) i) 8 from .inr (.inr (.inl dst))))) ?_
  refine Scoped.cons (g.observed (d := 876)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 880)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def chunkLog (b : Buffers) (q : Quic.FramesOut.State) (i tail : Nat) : Nat → List Event
  | 0 => wordExitLog b ++ byteLog b q i tail
  | j+1 => inlineWordLog b q i ++ chunkLog b q (i+8) tail j

theorem chunkLogSame {q' : Quic.FramesOut.State} (same : Same q q') (b : Buffers) (i tail j : Nat) :
    chunkLog b q i tail j = chunkLog b q' i tail j := by
  induction j generalizing i with
  | zero => rw [chunkLog,chunkLog,byteLogSame same]
  | succ j ih =>
    simp only [chunkLog,inlineWordLog,sourceAt,payloadStart,offsetEnd,same.sent,same.app.length,ih]

theorem chunkCost (b : Buffers) (q : Quic.FramesOut.State) (i tail j : Nat) :
    (chunkLog b q i tail j).length ≤ 7*(tail + 8*j) + 3 := by
  induction j generalizing i with
  | zero =>
    rw [chunkLog,List.length_append]
    have : (wordExitLog b).length = 2 := rfl
    have := byteLogCost b q i tail
    omega
  | succ j ih =>
    rw [chunkLog,List.length_append]
    have : (inlineWordLog b q i).length = 6 := rfl
    have := ih (i+8)
    omega

theorem chunkWalk (e : Loaded l a) (m : Inline a q base s 860 i n) {tail j : Nat}
    (split : n = tail + 8*j) (small : tail < 8) :
    ∃ t, Path engine os.profile a.b (chunkLog a.b q i tail j) s t ∧
      Scoped os.profile a.b (chunkLog a.b q i tail j) ∧
      Active a t 904 (sizeCursor a.b q) ∧
      Placed base (bytes t.mem) (a.b.atByte (payloadStart a.b q)) (payloadBytes a.b q (bytes a.initial.mem)) ∧
      reg t 0 = a.b.atByte (payloadEnd a.b q) := by
  induction j generalizing s i n with
  | zero =>
    have z : n = tail := by omega
    rw [z] at m
    obtain ⟨u,test,h⟩ := testEight e m
    rw [if_pos small] at h
    obtain ⟨t,path,out⟩ := inlineWalk e h
    exact ⟨t,test.append path,(wordExitScope e).append (byteLogScope e m.filled.room m.remaining),out⟩
  | succ j ih =>
    have len := m.remaining
    have size : n = tail+8*j+8 := by omega
    rw [size] at m
    obtain ⟨u,next,h⟩ := inlineWord e m
    obtain ⟨t,path,scope,out⟩ := ih h rfl
    exact ⟨t,next.append path,(inlineWordScope e m.filled.room (by omega)).append scope,out⟩

end Quic.FramesOut.ARM64
