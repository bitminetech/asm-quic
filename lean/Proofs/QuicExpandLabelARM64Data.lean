import Proofs.QuicExpandLabelARM64Transfer

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

structure Secret (s : State) (m : Memory) : Prop where
  header : Header m.read64 (spot s 832)
  data : collect m.read8 (spot s 856) 32 = collect s.mem.read8 (reg s 0) 32

theorem collect_word (h : m.read64 src = l.read64 dst) :
    collect m.read8 src 8 = collect l.read8 dst 8 := by
  apply collect_eq
  intro i hi
  unfold atByte
  rw [← Quic.MessageHash.ARM64.extractRead _ _ _ hi,h,Quic.MessageHash.ARM64.extractRead _ _ _ hi]

theorem Local.secretWord (e : Entry os base s) (fixed : Local s m) (hi : i+8 ≤ 32) :
    m.read64 (atByte (reg s 0) i) = s.mem.read64 (atByte (reg s 0) i) := by
  apply read64_agrees
  intro j hj
  apply fixed.unchanged
  change stackFree s (atByte (atByte (reg s 0) i) j)
  rw [plus]
  exact e.off.mpr (e.buffers.secret.away (i:=i+j) (by omega))

theorem secretWords (s : State) (m : Memory)
    (a : m.read64 (spot s 856) = s.mem.read64 (atByte (reg s 0) 0))
    (b : m.read64 (spot s 864) = s.mem.read64 (atByte (reg s 0) 8))
    (c : m.read64 (spot s 872) = s.mem.read64 (atByte (reg s 0) 16))
    (d : m.read64 (spot s 880) = s.mem.read64 (atByte (reg s 0) 24)) :
    collect m.read8 (spot s 856) 32 = collect s.mem.read8 (reg s 0) 32 := by
  have h := collect_word a
  rw [show atByte (reg s 0) 0 = reg s 0 by simp [atByte]] at h
  rw [collect_split m.read8 _ 24 8,collect_split s.mem.read8 _ 24 8,
    collect_split m.read8 _ 16 8,collect_split s.mem.read8 _ 16 8,
    collect_split m.read8 _ 8 8,collect_split s.mem.read8 _ 8 8]
  unfold spot at *
  rw [plus,plus,plus,h,collect_word b,collect_word c,collect_word d]

def Same (s : State) (m l : Memory) (i n : Nat) : Prop :=
  ∀ p, within (spot s i) n p → l.cells p = m.cells p

theorem Same.trans {o : Memory} (h : Same s m l i n) (p : Same s l o i n) : Same s m o i n :=
  fun a ha => (p a ha).trans (h a ha)

theorem Same.word (e : Entry os base s) (h : Same s m l i n)
    (lo : i ≤ k) (hi : k+8 ≤ i+n) (fit : i+n ≤ 1408) :
    l.read64 (spot s k) = m.read64 (spot s k) := by
  apply read64_agrees
  intro j hj
  apply h
  change within (spot s i) n (atByte (spot s k) j)
  rw [plus,within,e.stack.index (by omega),e.stack.index (by omega)]
  omega

theorem Same.bytes (e : Entry os base s) (h : Same s m l i n)
    (lo : i ≤ k) (hi : k+j ≤ i+n) (fit : i+n ≤ 1408) :
    collect l.read8 (spot s k) j = collect m.read8 (spot s k) j := by
  apply collect_eq
  intro x hx
  have hit : within (spot s i) n (atByte (spot s k) x) := by
    rw [plus,within,e.stack.index (by omega),e.stack.index (by omega)]
    omega
  simp only [Memory.read8,h _ hit]

theorem Changed.same (e : Entry os base s) (d : Changed s i n m l)
    (start : i < 1408) (bound : k < 1408) (apart : i+n ≤ k ∨ k+j ≤ i) :
    Same s m l k j := by
  intro p hp
  apply d.cells
  rw [within,e.stack.index start]
  rw [within,e.stack.index bound] at hp
  omega

theorem Secret.keep (e : Entry os base s) (h : Secret s m) (same : Same s m l 832 56) :
    Secret s l := by
  refine ⟨h.header.keep ?_,(same.bytes e (by decide) (by decide) (by decide)).trans h.data⟩
  intro q hq
  rw [plus]
  exact same.word e (by omega) (by omega) (by decide)

end Quic.ExpandLabel.ARM64
