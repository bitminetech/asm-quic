import Proofs.QuicInitialDeriveAllocation
import Proofs.QuicInitialDeriveRISCV64Restore
import Proofs.QuicInitialDeriveRISCV64Jump
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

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

theorem floor (e : Entry p base s perm) : Stack (stack s) 416 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [stackNat e] <;> omega

theorem bottomNat (e : Entry p base s perm) :
    (bottom s).toNat = (stackPointer s).toNat - 2048 := by
  have := e.lower
  rw [bottom,BitVec.toNat_sub]
  simp; omega

theorem total (e : Entry p base s perm) : Stack (bottom s) 2048 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [bottomNat e] <;> omega

structure Held (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  arg : HasWord t 19 (BitVec.ofNat 64 (count p s))
  outPtr : HasWord t 18 (dst s)
  cidPtr : HasWord t 9 (cid s)
  init : Native.Initialized t
  slots : Slots p s t
  same : ∀ a, ¬ within (stack s) 416 a → (view p t).byteAt a = (view p s).byteAt a

abbrev tempReg (k : Nat) := xreg k ≠ .x2 ∧ xreg k ≠ .x9 ∧ xreg k ≠ .x18 ∧ xreg k ≠ .x19

theorem Held.set (h : Held p s t) (ok : tempReg k) :
    Held p s (RISCV64.set t next k v) :=
  ⟨h.sp.keep (Ne.symm ok.1),h.arg.keep (Ne.symm ok.2.2.2),h.outPtr.keep (Ne.symm ok.2.2.1),
    h.cidPtr.keep (Ne.symm ok.2.1),initializedSet h.init,h.slots,h.same⟩

theorem heldSet (_pos : At p base s (set t next k v) off) (h : Held p s t)
    (ok : tempReg k) : Held p s (set t next k v) := h.set ok

theorem Held.skip (h : Held p s t) : Held p s (skipped t x) := by
  refine ⟨h.sp.skip,h.arg.skip,h.outPtr.skip,h.cidPtr.skip,?_,h.slots,h.same⟩
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h.init

theorem Held.jump (h : Held p s t) : Held p s (jumped t x y) := by
  refine ⟨h.sp.jump,h.arg.jump,h.outPtr.jump,h.cidPtr.jump,?_,h.slots,h.same⟩
  unfold jumped stage
  repeat apply Native.initialized_put
  exact h.init

theorem Held.call (h : Held p s t) : Held p s (called t x y) := by
  refine ⟨h.sp.call (by decide),h.arg.call (by decide),h.outPtr.call (by decide),h.cidPtr.call (by decide),?_,h.slots,h.same⟩
  unfold called stage
  repeat apply Native.initialized_put
  exact h.init

variable {d : BitVec (8*n)}

theorem storeDelta (e : Entry p base s perm) (ok : writeAt p s (offset (stack s) i) n)
    (fit : i+n ≤ 416) (lo : i < 416) :
    Delta (stack s) i n (view p t).byteAt
      (view p (store p t next (offset (stack s) i) n d)).byteAt := by
  intro q sep
  apply outside e ok
  rintro j hj rfl
  exact sep (inside ((floor e).segment lo fit) hj)

theorem Held.write (h : Held p s t) (e : Entry p base s perm)
    (ok : writeAt p s (offset (stack s) i) n) (lo : 104 ≤ i)
    (hi : i+n ≤ 416) (pos : i < 416) :
    Held p s (store p t next (offset (stack s) i) n d) := by
  have delta := storeDelta (t:=t) (next:=next) (d:=d) e ok hi pos
  refine ⟨h.sp.stored,h.arg.stored,h.outPtr.stored,h.cidPtr.stored,initializedWrite h.init,?_,?_⟩
  · intro j hj
    refine Eq.trans ?_ (h.slots j hj)
    apply mapped_agrees
    intro k hk
    change (view _ _).byteAt (offset (stack s) (8 * j)+BitVec.ofNat 64 k) =
      (view _ _).byteAt (offset (stack s) (8 * j)+BitVec.ofNat 64 k)
    rw [addOffset]
    exact delta.kept (floor e) pos (by omega) (by omega)
  · intro a away
    exact (delta.outside (floor e) hi pos away).trans (h.same a away)

theorem Held.save (h : Held p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 52) :
    Held p s (store p t next (slot s i) 8 v) :=
  h.write e (slotGrant e hi) (by omega) (by omega) (by omega)

end Quic.InitialDerive.RISCV64
