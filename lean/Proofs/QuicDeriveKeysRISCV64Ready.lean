import Proofs.QuicDeriveKeysRISCV64Special
import Expected.QuicDeriveKeysRISCV64Outcome
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}



theorem At.move {off src : Nat} {v : Address} (h : At p base s t off)
    (e : Entry p base s perm) (read : HasWord t src v) (known : ValidReg src)
    (dst : Nat) (write : ValidReg dst) (site : Certified off 2 (.RTYPE (rx src,rx 0,rx dst,.ADD))) :
    let u := set t (offset base (off+2)) dst v
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+2) := by
  have path := h.addReg e (zero t) read (.inl rfl) (.inr known) dst write site
  rw [show (0 : Address) + v = v from BitVec.zero_add _] at path
  exact path


def phase : Part → Nat
  | .key => 56
  | .iv => 82
  | .hp => 112

structure Held (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8) : Prop where
  sp : HasWord t 2 (stack s)
  src : HasWord t 9 (srcPtr s)
  dst : HasWord t 18 (dstPtr s)
  init : Native.Initialized t
  slots : Slots p s t 13
  progress : Progress (bottom s) 1632 (pointers base s) (view p s).byteAt (view p t).byteAt done

structure Ready (p : Placement) (base : Address) (s t : RAMMachine) (k : Part) (done : List UInt8) : Prop
    extends Held p base s t done where
  pc : t.regs.get? .PC = some (expandPC base)
  ra : t.regs.get? .x1 = some (offset base (phase k))
  frame : Frame s t (writes p s)
  secret : t.regs.get? .x10 = some (srcPtr s)
  label : t.regs.get? .x11 = some (atByte (base+4150) k.literal)
  length : t.regs.get? .x12 = some (BitVec.ofNat 64 k.label.length)
  ctx : t.regs.get? .x13 = some 0
  cnt : t.regs.get? .x14 = some 0
  size : t.regs.get? .x15 = some (BitVec.ofNat 64 k.length)
  out : t.regs.get? .x16 = some (atByte (dstPtr s) k.start)

structure Returned (p : Placement) (base : Address) (s t : RAMMachine) (k : Part) (done : List UInt8) : Prop
    extends Held p base s t done where
  pos : At p base s t (phase k)
  result : HasWord t 10 (atByte (atByte (dstPtr s) k.start) k.length)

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

theorem pushed (e : Entry p base s perm) (h : Pushed p base s t 13) :
    Progress (bottom s) 1632 (pointers base s) (view p s).byteAt (view p t).byteAt [] :=
  beginFrame (fun a far => unchanged h.frame p a (e.stackAlias a far))

end Quic.DeriveKeys.RISCV64
