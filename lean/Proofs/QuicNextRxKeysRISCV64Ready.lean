import Proofs.QuicNextRxKeysRISCV64Restore
import Expected.QuicNextRxKeysRISCV64Outcome
import Proofs.QuicInstallKeysRISCV64Bridge
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {off : Nat}
theorem At.upper (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (3,rx 11,.AUIPC))) :
    let u := set t (offset base (off+4)) 11 (offset base off + 12288)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 3 (rx 11) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl


theorem wordRead (mapping : LinuxMapping) (p : Address) : mappedBytes mapping p 8 = Quic.CrxTouches.Registered.read64 mapping.byteAt p := by
  simp only [mappedBytes, BitVec.add_assoc]
  unfold Quic.CrxTouches.Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  change i < 64 at hi
  simp only [Nat.sub_sub, show 8+8=16 by decide, show 8+16=24 by decide,
    show 8+24=32 by decide, show 8+32=40 by decide, show 8+40=48 by decide,
    show 8+48=56 by decide]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false]



structure Held (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  owner : HasWord t 9 (conn s)
  init : Native.Initialized t
  slots : Slots p s t 13

def same (p : Placement) (s t : RAMMachine) :=
  Outside (bottom s) 1824 (view p s).byteAt (view p t).byteAt

structure First (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Held p s t where
  outside : same p s t
  pc : t.regs.get? .PC = some (expandPC base)
  ra : t.regs.get? .x1 = some (offset base 70)
  frame : Frame s t (writes p s)
  secret : t.regs.get? .x10 = some (source (pointers base s) (view p s).byteAt)
  label : t.regs.get? .x11 = some (base+13983)
  length : t.regs.get? .x12 = some 7
  ctx : t.regs.get? .x13 = some 0
  cnt : t.regs.get? .x14 = some 0
  size : t.regs.get? .x15 = some 32
  out : t.regs.get? .x16 = some (tmp s)

structure Middle (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Held p s t where
  pos : At p base s t 70
  progress : Staged (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt

structure Second (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Held p s t where
  pc : t.regs.get? .PC = some (childPC base)
  ra : t.regs.get? .x1 = some (offset base 80)
  frame : Frame s t (writes p s)
  secret : t.regs.get? .x10 = some (tmp s)
  out : t.regs.get? .x11 = some (dstAt s)
  progress : Staged (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt

structure Returned (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Held p s t where
  pos : At p base s t 80
  result : HasWord t 10 (dstAt s+48)
  progress : Derived (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt

def expanded (base : Address) (fall : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base fall)) .nextPC (expandPC base)) .x1 (offset base fall)) .PC (expandPC base)

theorem At.expandCall {off : Nat} {delta : BitVec 21} (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.JAL (delta,rx 1)))
    (eq : offset base off + delta.signExtend 64 = expandPC base) :
    Path base t [observe (offset base off) off t] (expanded base (off+4) t) := by
  have f := stageFrame h (offset base (off+4))
  have al : Sail.BitVec.access (expandPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.expandAlign;omega)
  rw [← eq] at al
  have effect := jump_link delta _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    al (e.controls _ f).1
  rw [eq] at effect
  exact h.one e site (expandPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem expandedWord {k fall : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (expanded base fall t) k v := by
  simpa only [HasWord,expanded,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h


theorem unchanged {scope : Nat → Prop} (h : Frame s t scope) (p : Placement)
    (a : Address) (sep : ¬scope (p.physical a).toNat) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.2 _ sep)


def invoked (base : Address) (fall : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base fall)) .nextPC (childPC base)) .x1 (offset base fall)) .PC (childPC base)

theorem At.deriveCall {off : Nat} {delta : BitVec 21} (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.JAL (delta,rx 1)))
    (eq : offset base off + delta.signExtend 64 = childPC base) :
    Path base t [observe (offset base off) off t] (invoked base (off+4) t) := by
  have f := stageFrame h (offset base (off+4))
  have al : Sail.BitVec.access (childPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.childAlign;omega)
  rw [← eq] at al
  have effect := jump_link delta _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    al (e.controls _ f).1
  rw [eq] at effect
  exact h.one e site (childPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem invokedWord {k fall : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (invoked base fall t) k v := by
  simpa only [HasWord,invoked,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h



end Quic.NextRxKeys.RISCV64
