import Proofs.QuicExpandLabelRISCV64Restore
import Proofs.QuicExpandLabelRISCV64Jump
import Proofs.QuicExpandLabelRISCV64ChildSites
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def touch (base : Address) (off : Nat) (wr : Bool) (a : Address) (width : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(if wr then .write else .read,a,width)]⟩

theorem reg5 (h : HasWord t 5 v) : reg t .x5 = v := by
  change t.regs.get? .x5 = some v at h
  simp [reg,h]

theorem reg6 (h : HasWord t 6 v) : reg t .x6 = v := by
  change t.regs.get? .x6 = some v at h
  simp [reg,h]

theorem reg12 (h : HasWord t 12 v) : reg t .x12 = v := by
  change t.regs.get? .x12 = some v at h
  simp [reg,h]

theorem reg13 (h : HasWord t 13 v) : reg t .x13 = v := by
  change t.regs.get? .x13 = some v at h
  simp [reg,h]

theorem reg15 (h : HasWord t 15 v) : reg t .x15 = v := by
  change t.regs.get? .x15 = some v at h
  simp [reg,h]

theorem alignedOffset (a : Address) (al : a.toNat % 8 = 0) (i : Nat) (hi : i%8 = 0) :
    (offset a i).toNat % 8 = 0 := by
  simp only [offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem initializedSet {next : Address} (h : Native.Initialized t) :
    Native.Initialized (set t next k v) := by
  unfold set stage
  repeat apply Native.initialized_put
  exact h

theorem initializedWrite {d : BitVec (8*n)} (h : Native.Initialized t) :
    Native.Initialized (store p t next a n d) := by
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h .nextPC next r hr hn hs


def rd (p : Placement) (s : RAMMachine) (a : Address) := mappedBytes (view p s) a 8

theorem floor (e : Entry p base s perm) : Stack (stack s) 592 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [stackNat e] <;> omega

theorem bottomNat (e : Entry p base s perm) :
    (bottom s).toNat = (stackPointer s).toNat - 1520 := by
  have := e.lower
  rw [bottom,BitVec.toNat_sub]
  simp; omega

theorem total (e : Entry p base s perm) : Stack (bottom s) 1520 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [bottomNat e] <;> omega

structure Held (tag : Address) (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  secret : HasWord t 9 (pointers s).secret
  label : HasWord t 18 (pointers s).label
  labelLen : HasWord t 19 (pointers s).labelLen
  context : HasWord t 20 (pointers s).context
  contextLen : HasWord t 21 (pointers s).contextLen
  length : HasWord t 22 (pointers s).length
  dst : HasWord t 23 (pointers s).dst
  infoPtr : HasWord t 24 tag
  init : Native.Initialized t
  slots : Slots p s t

abbrev tempReg (k : Nat) := xreg k ≠ .x2 ∧ xreg k ≠ .x9 ∧ xreg k ≠ .x18 ∧ xreg k ≠ .x19 ∧ xreg k ≠ .x20 ∧ xreg k ≠ .x21 ∧ xreg k ≠ .x22 ∧ xreg k ≠ .x23 ∧ xreg k ≠ .x24

theorem Held.set (h : Held tag p s t) (ok : tempReg k) :
    Held tag p s (RISCV64.set t next k v) :=
  ⟨h.sp.keep (Ne.symm ok.1),
    h.secret.keep (Ne.symm ok.2.1),
    h.label.keep (Ne.symm ok.2.2.1),
    h.labelLen.keep (Ne.symm ok.2.2.2.1),
    h.context.keep (Ne.symm ok.2.2.2.2.1),
    h.contextLen.keep (Ne.symm ok.2.2.2.2.2.1),
    h.length.keep (Ne.symm ok.2.2.2.2.2.2.1),
    h.dst.keep (Ne.symm ok.2.2.2.2.2.2.2.1),
    h.infoPtr.keep (Ne.symm ok.2.2.2.2.2.2.2.2),initializedSet h.init,h.slots⟩

theorem heldSet (_pos : At p base s (set t next k v) off) (h : Held tag p s t)
    (ok : tempReg k) : Held tag p s (set t next k v) := h.set ok

theorem Held.skip (h : Held tag p s t) : Held tag p s (skipped t x) := by
  refine ⟨h.sp.skip,
    h.secret.skip,
    h.label.skip,
    h.labelLen.skip,
    h.context.skip,
    h.contextLen.skip,
    h.length.skip,
    h.dst.skip,
    h.infoPtr.skip,?_,h.slots⟩
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h.init

theorem Held.jump (h : Held tag p s t) : Held tag p s (jumped t x y) := by
  refine ⟨h.sp.jump,
    h.secret.jump,
    h.label.jump,
    h.labelLen.jump,
    h.context.jump,
    h.contextLen.jump,
    h.length.jump,
    h.dst.jump,
    h.infoPtr.jump,?_,h.slots⟩
  unfold jumped stage
  repeat apply Native.initialized_put
  exact h.init

theorem Held.call (h : Held tag p s t) : Held tag p s (called t x y) := by
  refine ⟨h.sp.call (by decide),
    h.secret.call (by decide),
    h.label.call (by decide),
    h.labelLen.call (by decide),
    h.context.call (by decide),
    h.contextLen.call (by decide),
    h.length.call (by decide),
    h.dst.call (by decide),
    h.infoPtr.call (by decide),?_,h.slots⟩
  unfold called stage
  repeat apply Native.initialized_put
  exact h.init

variable {d : BitVec (8*n)}

theorem Held.withSlots (h : Held tag p s t)
    (slots : Slots p s (store p t next a n d)) :
    Held tag p s (store p t next a n d) :=
  ⟨h.sp.stored,
    h.secret.stored,
    h.label.stored,
    h.labelLen.stored,
    h.context.stored,
    h.contextLen.stored,
    h.length.stored,
    h.dst.stored,
    h.infoPtr.stored,initializedWrite h.init,slots⟩

theorem storeDelta (e : Entry p base s perm) (ok : writeAt p s (offset (stack s) i) n)
    (fit : i+n ≤ 592) (lo : i < 592) :
    Delta (stack s) i n (view p t).byteAt
      (view p (store p t next (offset (stack s) i) n d)).byteAt := by
  intro q sep
  apply outside e ok
  rintro j hj rfl
  exact sep (inside ((floor e).segment lo fit) hj)

theorem Held.write (h : Held tag p s t) (e : Entry p base s perm)
    (ok : writeAt p s (offset (stack s) i) n) (lo : 104 ≤ i)
    (hi : i+n ≤ 592) (pos : i < 592) :
    Held tag p s (store p t next (offset (stack s) i) n d) := by
  have delta := storeDelta (t:=t) (next:=next) (d:=d) e ok hi pos
  apply h.withSlots
  · intro j hj
    refine Eq.trans ?_ (h.slots j hj)
    apply mapped_agrees
    intro k hk
    change (view _ _).byteAt (offset (stack s) (8 * j)+BitVec.ofNat 64 k) =
      (view _ _).byteAt (offset (stack s) (8 * j)+BitVec.ofNat 64 k)
    rw [addOffset]
    exact delta.kept (floor e) pos (by omega) (by omega)

theorem Held.save (h : Held tag p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 74) :
    Held tag p s (store p t next (slot s i) 8 v) :=
  h.write e (slotGrant e hi) (by omega) (by omega) (by omega)

end Quic.ExpandLabel.RISCV64
