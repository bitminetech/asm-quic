import Proofs.QuicMessageHashARM64Resume
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained store8 store64)
open Crypto.ARM64.Imported (read8_write8 write64_byte)
variable {m n : Memory} {k i j : Nat}

def protect (s : State) (p : Address) : Prop :=
  (free s p ∨ region (stack s) 0 96 p) ∧
    ¬region (tls s) 616 32 p ∧ ¬region (tls s) 720 44 p

structure Stable (s : State) (m : Memory) : Prop where
  keep : Retained s.mem m
  frame : ∀ p, protect s p → m.cells p = (saves s 6).cells p

theorem startStable (e : Entry base delta s) (h : Resumed base s t) : Stable s t.mem := by
  refine ⟨h.keep,fun p hp => h.frame p ?_ hp.2.1⟩
  rcases hp.1 with freeP | ⟨i,hi,rfl⟩
  · unfold free at freeP
    unfold childFree
    omega
  · unfold childFree
    rw [slotNat e (by omega)]
    omega

theorem Stable.away (h : Stable s m) (e : Entry base delta s) (p : Address)
    (f : free s p) (d : ¬region (tls s) 616 32 p) (o : ¬region (tls s) 720 44 p) :
    m.cells p = s.mem.cells p :=
  (h.frame p ⟨.inl f,d,o⟩).trans (childAway e f)

theorem Stable.code (h : Stable s m) (e : Entry base delta s) : HasImage base m := by
  apply keptImage e
  intro p f o
  exact h.away e p f (outsideRegion e o (by decide)) (outsideRegion e o (by decide))

theorem Stable.write (h : Stable s m) (grant : s.mem.canWrite a k = true) :
    m.canWrite a k = true := (writable h.keep _ _).trans grant

theorem Stable.store (h : Stable s m) (v : Address)
    (sep : ∀ p, protect s p → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i) :
    Stable s (m.write64 a v) :=
  ⟨store64 h.keep,fun p hp => (write64_outside _ _ _ _ (sep p hp)).trans (h.frame p hp)⟩

theorem Stable.put (h : Stable s m) (v : Address) (lo : 720 ≤ k) (hi : k+8 ≤ 764) :
    Stable s (m.write64 (offset (tls s) k) v) := by
  apply h.store
  intro p hp i fit eq
  apply hp.2.2
  refine ⟨k+i-720,by omega,?_⟩
  rw [eq,addOffset,Nat.add_sub_of_le (by omega)]

def Output (s : State) (m : Memory) (n : Nat) :=
  Progress (tls s) (transcript s) m.read8 m.read8 n

theorem rebase {before : Memory} (h : Progress (tls s) (transcript s) before.read8 m.read8 k) :
    Output s m k := ⟨h.source,h.done,fun _ _ => rfl⟩

theorem headerOne (h : Stable s m) (out : Output s m k) (fit : k < 4)
    {v : BitVec 8} (hv : v = (replace (transcript s))[k]!.toBitVec) :
    let b := m.write8 (offset (tls s) (728+k)) v
    Stable s b ∧ Output s b (k+1) := by
  refine ⟨⟨store8 h.keep,?_⟩,?_⟩
  · intro p hp
    have sep : p ≠ offset (tls s) (728+k) := fun eq =>
      hp.2.2 ⟨8+k,by omega,by rw [← Nat.add_assoc];exact eq⟩
    simp [Memory.write8,sep,h.frame p hp]
  · apply rebase (before:=m)
    apply Progress.one out (by omega)
    · intro p sep;rw [read8_write8,if_neg sep]
    · rw [read8_write8,if_pos rfl,hv]

theorem busyRegion (e : Entry base delta s) (lo : 96 ≤ k) (hi : k < 112) :
    ¬protect s (offset (stack s) k) := by
  intro h
  rcases h.1 with f | ⟨j,hj,eq⟩
  · exact slotBusy e hi f
  · have := offsetInj (by omega) (by omega) eq
    omega

theorem scratch (e : Entry base delta s) (h : Stable s m) (out : Output s m 4)
    (v : Address) (lo : 96 ≤ k) (hi : k+8 ≤ 112) :
    Stable s (m.write64 (offset (stack s) k) v) ∧ Output s (m.write64 (offset (stack s) k) v) 4 := by
  have same (j : Nat) (fit : j < 8168) :
      (m.write64 (offset (stack s) k) v).read8 (offset (tls s) j) = m.read8 (offset (tls s) j) := by
    have cells := write64_outside m (offset (stack s) k) (offset (tls s) j) v (by
      intro i hi' eq
      rw [addOffset] at eq
      have f := tlsFree e fit
      rw [eq] at f
      exact slotBusy e (by omega) f)
    simp only [Memory.read8,cells]
  refine ⟨h.store v ?_,?_,?_,fun _ _ => rfl⟩
  · intro p hp i fit eq
    rw [eq,addOffset] at hp
    exact busyRegion e (by omega) (by omega) hp
  · intro i hi'
    rw [same _ (by rw [hashLen] at hi';omega)]
    exact out.source _ hi'
  · intro i hi'
    rw [same _ (by omega)]
    exact out.done _ hi'

theorem extractRead (m : Memory) (p : Address) (k : Nat) (lt : k < 8) :
    (m.read64 p).extractLsb' (8*k) 8 = m.read8 (p + BitVec.ofNat 64 k) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Memory.read64
  · erw [BitVec.extractLsb'_append_eq_right (w:=56) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=48) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=40) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=40) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=32) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=40) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=32) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=24) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=40) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=32) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=24) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=16) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=40) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=32) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=24) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=16) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_right (w:=8) (w':=8)]
  · erw [BitVec.extractLsb'_append_eq_of_le (v:=56) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=48) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=40) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=32) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=24) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=16) (w:=8) (by decide),
        BitVec.extractLsb'_append_eq_of_le (v:=8) (w:=8) (by decide),
        BitVec.extractLsb'_eq_self]

theorem wordFrame (m : Memory) (a v : Address) (k : Nat) :
    Change m.read8 (m.write64 (offset a k) v).read8 a k 8 := by
  intro p hp
  have cells := write64_outside m (offset a k) p v (by
    intro i hi eq
    exact hp ⟨i,hi,eq.trans (addOffset a k i)⟩)
  simp only [Memory.read8,cells]

theorem transfer (h : Stable s m) (out : Output s m (4+k)) (fit : k+8 ≤ 32) :
    let b := m.write64 (offset (tls s) (732+k)) (m.read64 (offset (tls s) (616+k)))
    Stable s b ∧ Output s b (4+(k+8)) := by
  refine ⟨h.put _ (by omega) (by omega),?_⟩
  rw [← Nat.add_assoc]
  apply rebase (before:=m)
  apply Progress.copy out fit (wordFrame _ _ _ _)
  intro i hi
  rw [← addOffset _ (732+k) i,← addOffset _ (616+k) i]
  exact (write64_byte _ _ _ ⟨i,hi⟩).trans (extractRead _ _ i hi)

#print axioms transfer
end Quic.MessageHash.ARM64
