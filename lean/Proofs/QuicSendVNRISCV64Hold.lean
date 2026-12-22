import Proofs.QuicSendVNRISCV64Reject
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {i j k n off : Nat} {preDraw : Prop} {next v x y src : Address}

structure Held (p : Placement) (s t : RAMMachine) (preDraw : Prop) : Prop where
  sp : HasWord t 2 (stack s)
  header : HasWord t 18 (pointers s).header
  size : HasWord t 19 (BitVec.ofNat 64 (packetSize (data p s).d (data p s).s))
  dst : HasWord t 20 (data p s).slot
  node : HasWord t 25 (pointers s).node
  init : preDraw → Native.Initialized t
  slots : Slots p s t

abbrev tempReg (k : Nat) := xreg k ≠ .x2 ∧ xreg k ≠ .x18 ∧ xreg k ≠ .x19 ∧
  xreg k ≠ .x20 ∧ xreg k ≠ .x25

theorem Held.set (h : Held p s t preDraw) (ok : tempReg k) :
    Held p s (RISCV64.set t next k v) preDraw :=
  ⟨h.sp.keep (Ne.symm ok.1),h.header.keep (Ne.symm ok.2.1),h.size.keep (Ne.symm ok.2.2.1),
    h.dst.keep (Ne.symm ok.2.2.2.1),h.node.keep (Ne.symm ok.2.2.2.2),
    fun hi => initializedSet (h.init hi),h.slots⟩

theorem heldSet (_pos : At p base s (set t next k v) off) (h : Held p s t preDraw)
    (ok : tempReg k) : Held p s (set t next k v) preDraw := h.set ok

theorem Held.skip (h : Held p s t preDraw) :
    Held p s (skipped t x) preDraw := by
  refine ⟨h.sp.skip,h.header.skip,h.size.skip,h.dst.skip,h.node.skip,?_,h.slots⟩
  intro hp
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h.init hp

theorem Held.jump (h : Held p s t preDraw) :
    Held p s (jumped t x y) preDraw := by
  refine ⟨h.sp.jump,h.header.jump,h.size.jump,h.dst.jump,h.node.jump,?_,h.slots⟩
  intro hp
  unfold jumped stage
  repeat apply Native.initialized_put
  exact h.init hp

theorem Held.call (h : Held p s t preDraw) :
    Held p s (called t x y) preDraw := by
  refine ⟨h.sp.call (by decide),h.header.call (by decide),h.size.call (by decide),h.dst.call (by decide),h.node.call (by decide),?_,h.slots⟩
  intro hp
  unfold called stage
  repeat apply Native.initialized_put
  exact h.init hp

theorem initializedWrite {d : BitVec (8*n)} (h : Native.Initialized t) :
    Native.Initialized (store p t next a n d) := by
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h .nextPC next r hr hn hs

theorem Held.save (h : Held p s t preDraw) (e : Entry p base s perm)
    (lo : 13 ≤ i) (hi : i < 20) :
    Held p s (store p t next (slot s i) 8 v) preDraw :=
  ⟨h.sp.stored,h.header.stored,h.size.stored,h.dst.stored,h.node.stored,
    fun hp => initializedStore (h.init hp),Slots.save e h.slots lo hi⟩

theorem grantQueue (sl : readySlot p s) (len : i+n ≤ (data p s).size)
    (w : n = 1 ∨ n = 8) (al : (offset (data p s).slot i).toNat % n = 0) :
    within (data p s).actions (data p s).extent (offset (data p s).slot i) n := by
  have fit : (data p s).used+(data p s).size ≤ (data p s).extent := sl.fit
  exact ⟨w,(data p s).used + i,by omega,Slot.atList _ _,al⟩

theorem queueWrite (sl : readySlot p s) (len : i+n ≤ (data p s).size)
    (w : n = 1 ∨ n = 8) (al : (offset (data p s).slot i).toNat % n = 0) :
    writeAt p s (offset (data p s).slot i) n :=
  .inr (.inr (.inr (grantQueue sl len w al)))

theorem stackWriteKeep (e : Entry p base s perm) (hi : i < 20)
    (ha : stackFree s a) :
    (view p (store p t next (slot s i) 8 v)).byteAt a = (view p t).byteAt a := by
  apply outside e (slotGrant p s hi)
  intro j hj eq
  apply (e.stackSep ha).1
  rw [eq]
  exact slotOwn p s hi hj

end Quic.SendVN.RISCV64
