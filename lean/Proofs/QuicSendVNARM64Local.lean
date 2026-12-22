import Proofs.QuicSendVNARM64Restore
import Proofs.QuicSendVNSize
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

structure Local (s : State) (m : Memory) : Prop where
  stable : Stable s m
  unchanged : ∀ a, stackFree s a → m.cells a = s.mem.cells a

theorem initial (e : Entry os base s) : Local s (saves s 6) := by
  have r : Retained s.mem (saves s 6) := (prefixPath e).keeps
  refine ⟨⟨r,fun _ _ => rfl⟩,?_⟩
  intro a sep
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi sep

theorem Local.write (h : Local s m) (e : Entry os base s)
    (lo : 96 ≤ i) (hi : i+8 ≤ 144) (v : Address) :
    Local s (m.write64 (offset (stack s) i) v) := by
  have sep (a : Address) (ha : stackFree s a ∨ s.sp.toNat-144 ≤ a.toNat ∧ a.toNat < s.sp.toNat-48) :
      (m.write64 (offset (stack s) i) v).cells a = m.cells a := by
    apply write64_outside
    intro j hj eq
    rw [show offset (stack s) i + BitVec.ofNat 64 j = offset (stack s) (i+j) from plus _ _ _] at eq
    have := congrArg BitVec.toNat eq
    rw [slotNat e (by omega)] at this
    have := e.room
    unfold stackFree at ha
    omega
  refine ⟨⟨store64 h.stable.keep,?_⟩,?_⟩
  · intro a ha
    exact (sep a (Or.imp_left (fun h => h.1) ha)).trans (h.stable.frame _ ha)
  · intro a ha
    exact (sep a (.inl ha)).trans (h.unchanged a ha)

theorem Local.read (h : Local s m) (f : Address → Prop)
    (src : Slice f a k) (sep : ∀ p, f p → stackFree s p) (fit : i+8 ≤ k) :
    m.read64 (offset a i) = s.mem.read64 (offset a i) := by
  apply read64_agrees
  intro j hj
  exact h.unchanged _ (sep _ (src.word i fit j hj))

theorem Local.header (h : Local s m) (e : Entry os base s) (i : Nat) (fit : i+8 ≤ 32) :
    m.read64 (offset (reg s 0) i) = s.mem.read64 (offset (reg s 0) i) :=
  h.read _ e.geometry.header (fun _ ha => ha.1.1) fit

theorem Local.actions (h : Local s m) (e : Entry os base s) :
    m.read64 (reg s 28+8) = (data s).actions :=
  h.read _ e.geometry.scratch (fun _ ha => ha.1.1) (i:=8) (by decide)

theorem Local.list (h : Local s m) (e : Entry os base s) (i : Nat) (fit : i+8 ≤ (data s).extent) :
    m.read64 (offset (data s).actions i) = s.mem.read64 (offset (data s).actions i) :=
  h.read _ e.geometry.queue (fun _ ha => ha.1) fit

end Quic.SendVN.ARM64
