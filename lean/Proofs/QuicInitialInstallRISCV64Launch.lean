import Proofs.QuicInitialDeriveAllocation
import Proofs.QuicInitialInstallRISCV64Restore
import Proofs.QuicInitialInstallRISCV64Jump
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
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

theorem floor (e : Entry p base s perm) : Stack (stack s) 224 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [stackNat e] <;> omega

theorem bottomNat (e : Entry p base s perm) :
    (bottom s).toNat = (stackPointer s).toNat - 2272 := by
  have := e.lower
  rw [bottom,BitVec.toNat_sub]
  simp; omega

theorem total (e : Entry p base s perm) : Stack (bottom s) 2272 := by
  have := e.lower
  have := e.spAligned
  constructor <;> rw [bottomNat e] <;> omega

theorem offsetPlus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset a i j

theorem stackAt (s : RAMMachine) : atByte (bottom s) 2048 = stack s := by
  unfold bottom atByte stack; bv_omega

theorem narrow (e : Entry p base s perm) (hit : within (stack s) 224 a) :
    within (bottom s) 2272 a := by
  rw [within,stackNat e] at hit
  rw [within,bottomNat e]
  have := e.lower
  omega

theorem Pushed.same (h : Pushed p base s t 13) (e : Entry p base s perm)
    (a : Address) (away : ¬ within (stack s) 224 a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply h.frame.2
  rintro ⟨j,hj,eq⟩
  have own : writes p s (p.physical (offset (stack s) j)).toNat := by
    refine .inl ⟨2048+j,by omega,?_⟩
    change (p.physical (atByte (bottom s) (2048+j))).toNat = _
    rw [← plus,stackAt];rfl
  have same := e.unique _ a own (BitVec.eq_of_toNat_eq eq)
  exact away (same ▸ (floor e).absolute hj)


def launchLog (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
    [quiet base 28,quiet base 30,quiet base 32]

structure Issued (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (childPC base)
  frame : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  dst : HasWord t 10 (offset (stack s) 112)
  cidPtr : HasWord t 11 (cid s)
  connPtr : HasWord t 9 (conn s)
  ret : t.regs.get? .x1 = some (offset base 36)
  init : Native.Initialized t
  slots : Slots p s t
  same : ∀ a, ¬ within (stack s) 224 a → (view p t).byteAt a = (view p s).byteAt a

theorem childAligned (e : Entry p base s perm) : (childPC base).toNat % 4 = 0 := by
  have := e.aligned
  simp [childPC,BitVec.toNat_sub];omega

theorem launch (e : Entry p base s perm) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued p base s t := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    11 (valid 11 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  obtain ⟨p30,c⟩ := b.addi e (carried b h.sp (by decide)) (.inr (valid 2 (by decide)))
    10 (valid 10 (by decide)) 112 site30
  have dest : offset base 32 + (-41200 : BitVec 21).signExtend 64 = childPC base := by
    unfold offset;rw [BitVec.add_assoc,childPC,BitVec.sub_eq_add_neg];rfl
  have al := childAligned e
  obtain ⟨p32,pos,ret,frame⟩ := c.call e (-41200) site32 dest (by omega)
  exact ⟨_,run.trans (p28.trans (p30.trans p32)),pos,frame,
    (carried c (carried b h.sp (by decide)) (by decide)).call (by decide),
    (written c (by decide)).call (by decide),
    (carried c (written b (by decide)) (by decide)).call (by decide),
    (carried c (carried b h.connPtr (by decide)) (by decide)).call (by decide),
    ret,initializedCall (initializedSet (initializedSet h.init)),h.slots,h.same e⟩

#print axioms launch
end Quic.InitialInstall.RISCV64
