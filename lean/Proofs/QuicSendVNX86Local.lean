import Proofs.QuicSendVNX86Restore
import Proofs.QuicSendVNSize
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

structure Local (s : Cpu) (m : Mem) : Prop where
  stable : Stable s m
  unchanged : ∀ a, stackFree s a → m.read a = s.mem.read a

theorem initial (e : Entry os base s) : Local s (spills s 6) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro a sep
  apply prologueAway e 6 (by decide)
  have := e.stackLower
  unfold stackFree outside at sep
  unfold outside
  omega

theorem Local.write (h : Local s m) (e : Entry os base s)
    (lo : 7 ≤ i) (hi : i ≤ 18) (v : Val) :
    Local s (m.writeSize .q (spillAddress s i) v) := by
  have sep (a : Val) (ha : stackFree s a ∨ s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8) :
      (m.writeSize .q (spillAddress s i) v).read a = m.read a := by
    apply writeN_outside
    intro j hj eq
    change j < 8 at hj
    have := congrArg BitVec.toNat eq
    rw [slotByte e hi hj] at this
    have := e.stackLower
    unfold stackFree outside at ha
    omega
  constructor
  · intro a ha
    exact (sep a (ha.imp_left (fun h => h.1))).trans (h.stable _ ha)
  · intro a ha
    exact (sep a (.inl ha)).trans (h.unchanged a ha)

theorem Local.read (h : Local s m) (f : Val → Prop)
    (src : Slice f a k) (sep : ∀ p, f p → stackFree s p) (fit : i+8 ≤ k) :
    m.readSize .q (offset a i) = s.mem.readSize .q (offset a i) := by
  apply read_word_unchanged
  intro j hj
  exact h.unchanged _ (sep _ (src.word i fit j hj))

theorem Local.header (h : Local s m) (e : Entry os base s) (i : Nat) (fit : i+8 ≤ 32) :
    m.readSize .q (offset s.regs.rdi i) = s.mem.readSize .q (offset s.regs.rdi i) :=
  h.read _ e.geometry.header (fun _ ha => ha.1.1) fit

theorem Local.actions (h : Local s m) (e : Entry os base s) :
    m.readSize .q (s.regs.r14+8) = (data s).actions :=
  h.read _ e.geometry.scratch (fun _ ha => ha.1.1) (i:=8) (by decide)

theorem Local.list (h : Local s m) (e : Entry os base s) (i : Nat) (fit : i+8 ≤ (data s).extent) :
    m.readSize .q (offset (data s).actions i) = s.mem.readSize .q (offset (data s).actions i) :=
  h.read _ e.geometry.queue (fun _ ha => ha.1) fit

end Quic.SendVN.X86_64
