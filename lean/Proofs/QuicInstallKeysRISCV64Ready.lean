import Proofs.QuicInstallKeysRISCV64Extra
import Proofs.QuicInstallKeysRISCV64Bridge
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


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


def phase : Direction → Nat
  | .rx => 68
  | .tx => 78

def selected (p : Placement) (s : RAMMachine) (k : Direction) :=
  (args (pointers 0 s) (view p s).byteAt k).secret

structure Held (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8) : Prop where
  sp : HasWord t 2 (stack s)
  space : HasWord t 19 (flagsAt s)
  tx : HasWord t 21 (selected p s .tx)
  init : Native.Initialized t
  slots : Slots p s t 13
  progress : Progress (bottom s) 1744 (pointers base s) (view p s).byteAt (view p t).byteAt done

structure Ready (p : Placement) (base : Address) (s t : RAMMachine) (k : Direction) (done : List UInt8) : Prop
    extends Held p base s t done where
  pc : t.regs.get? .PC = some (childPC base)
  ra : t.regs.get? .x1 = some (offset base (phase k))
  frame : Frame s t (writes p s)
  secret : t.regs.get? .x10 = some (selected p s k)
  out : t.regs.get? .x11 = some (atByte (flagsAt s) k.start)

structure Returned (p : Placement) (base : Address) (s t : RAMMachine) (k : Direction) (done : List UInt8) : Prop
    extends Held p base s t done where
  pos : At p base s t (phase k)
  result : HasWord t 10 (atByte (flagsAt s) k.start + 48)

def expanded (base : Address) (fall : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base fall)) .nextPC (childPC base)) .x1 (offset base fall)) .PC (childPC base)

theorem At.expandCall {off : Nat} {delta : BitVec 21} (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.JAL (delta,rx 1)))
    (eq : offset base off + delta.signExtend 64 = childPC base) :
    Path base t [observe (offset base off) off t] (expanded base (off+4) t) := by
  have f := stageFrame h (offset base (off+4))
  have al : Sail.BitVec.access (childPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.childAlign;omega)
  rw [← eq] at al
  have effect := jump_link delta _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    al (e.controls _ f).1
  rw [eq] at effect
  exact h.one e site (childPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem expandedWord {k fall : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (expanded base fall t) k v := by
  simpa only [HasWord,expanded,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h


theorem unchanged {scope : Nat → Prop} (h : Frame s t scope) (p : Placement)
    (a : Address) (sep : ¬scope (p.physical a).toNat) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.2 _ sep)

theorem pushed (e : Entry p base s perm) (h : Pushed p base s t 13) :
    Progress (bottom s) 1744 (pointers base s) (view p s).byteAt (view p t).byteAt [] :=
  beginFrame (fun a far => unchanged h.frame p a (e.stackAlias a far))

end Quic.InstallKeys.RISCV64
