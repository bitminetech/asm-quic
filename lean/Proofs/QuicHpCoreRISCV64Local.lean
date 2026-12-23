import Proofs.QuicInitialDeriveAllocation
import Proofs.QuicHpCoreRISCV64Restore
import Proofs.QuicHpCoreRISCV64Call
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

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

theorem floor (e : Entry p base s perm) : Stack (stack s) 208 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [stackNat e] <;> omega

theorem bottomNat (e : Entry p base s perm) :
    (bottom s).toNat = (stackPointer s).toNat - 1696 := by
  have := e.lower
  rw [bottom,BitVec.toNat_sub]
  simp; omega

theorem total (e : Entry p base s perm) : Stack (bottom s) 1696 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [bottomNat e] <;> omega

theorem offsetPlus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset a i j

theorem stackAt (s : RAMMachine) : atByte (bottom s) 1488 = stack s := by
  unfold bottom atByte stack; bv_omega

theorem narrow (e : Entry p base s perm) (hit : within (stack s) 208 a) :
    within (bottom s) 1696 a := by
  rw [within,stackNat e] at hit
  rw [within,bottomNat e]
  have := e.lower
  omega

theorem Pushed.same (h : Pushed p base s t 13) (e : Entry p base s perm)
    (a : Address) (away : ¬ within (stack s) 208 a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply h.frame.2
  rintro ⟨j,hj,eq⟩
  have own : writes p s (p.physical (offset (stack s) j)).toNat := by
    refine .inl ⟨1488+j,by omega,?_⟩
    change (p.physical (atByte (bottom s) (1488+j))).toNat = _
    rw [← plus,stackAt];rfl
  have same := e.unique _ a own (BitVec.eq_of_toNat_eq eq)
  exact away (same ▸ (floor e).absolute hj)


structure Local (p : Placement) (s t : RAMMachine) : Prop where
  init : Native.Initialized t
  slots : Slots p s t
  same : ∀ a, ¬ within (stack s) 208 a → (view p t).byteAt a = (view p s).byteAt a

theorem Local.setReg (f : Local p s t) {off' : Nat} (_ : At p base s (set t next k v) off') :
    Local p s (set t next k v) := ⟨initializedSet f.init,f.slots,f.same⟩

theorem Local.write (f : Local p s t) (e : Entry p base s perm) {off' : Nat}
    (_ : At p base s (store p t next (slot s i) 8 v) off') (lo : 13 ≤ i) (hi : i < 26) :
    Local p s (store p t next (slot s i) 8 v) := by
  refine ⟨initializedStore f.init,Slots.save e f.slots lo hi,?_⟩
  intro a sep
  refine (outside e (slotGrant e hi) _ ?_).trans (f.same a sep)
  intro j fit eq
  rw [eq,slot,offsetPlus] at sep
  exact sep ((floor e).absolute (i:=8 * i+j) (by omega))

theorem Local.readSample (f : Local p s t) (e : Entry p base s perm) (fit : i+8 ≤ 16) :
    rd p t (offset (sample s) i) = rd p s (offset (sample s) i) := by
  apply mapped_agrees
  intro j hj
  apply f.same
  change ¬within (stack s) 208 (offset (offset (sample s) i) j)
  rw [offsetPlus]
  intro hit
  apply e.buffers.sample.apart _ _ (narrow e hit)
  exact inside (a:=sample s) e.buffers.sample.bound (by omega)

theorem sampleGrant (e : Entry p base s perm) (fit : i+8 ≤ 16) (al : i%8=0) :
    readAt p s (offset (sample s) i) 8 :=
  .inr ⟨.inr rfl,i,fit,rfl,alignedOffset _ e.buffers.sampleAligned i al⟩

theorem childAligned (e : Entry p base s perm) : (childPC base).toNat % 2 = 0 := by
  have := e.aligned
  simp [childPC,BitVec.toNat_add];omega

end Quic.HpCore.RISCV64
