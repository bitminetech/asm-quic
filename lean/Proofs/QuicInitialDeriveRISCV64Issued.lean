import Expected.QuicInitialDeriveRISCV64Outcome
import Proofs.QuicInitialDeriveRISCV64Pair

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}

def keyAt (p : Placement) (base : Address) (s t : RAMMachine) (side : Side) :=
  collect (view p t).byteAt (slot s 30) 32 = secret (input (pointers base s) (count p s) (view p s).byteAt) side

structure Issued (p : Placement) (base : Address) (s t : RAMMachine) (ra : Nat) (done : List UInt8) : Prop where
  frame : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  link : t.regs.get? .x1 = some (offset base ra)
  outPtr : HasWord t 18 (dst s)
  init : Native.Initialized t
  slots : Slots p s t
  progress : Progress (bottom s) 2048 (pointers base s) (view p s).byteAt (view p t).byteAt done
  seed : Quic.ExpandLabel.collect (view p t).byteAt (slot s 26) 32 =
    initial (input (pointers base s) (count p s) (view p s).byteAt)

structure ForExpand (p : Placement) (base : Address) (s t : RAMMachine) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued p base s t ra done where
  pc : t.regs.get? .PC = some (expandPC base)
  args : Quic.ExpandLabel.RISCV64.pointers t =
    InitialDerive.expand (pointers base s) (slot s 26) (slot s 30) side

structure ForDerive (p : Placement) (base : Address) (s t : RAMMachine) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued p base s t ra done where
  pc : t.regs.get? .PC = some (derivePC base)
  args : Quic.DeriveKeys.RISCV64.pointers (derivePC base) t =
    InitialDerive.derive (pointers base s) (slot s 30) side
  key : keyAt p base s t side

theorem Issued.pointer (h : Issued p base s t ra done) : stackPointer t = stack s := by
  have sp : t.regs.get? .x2 = some (stack s) := h.sp
  simp [stackPointer,sp]

theorem Issued.available (h : Issued p base s t ra done) (le : done.length ≤ 96) : Available p s t := by
  refine ⟨h.frame,h.pointer,?_⟩
  intro a off sep
  apply h.progress.frame _ off
  change ¬within (dst s) done.length a
  unfold within at *
  omega

theorem Issued.returnEq (h : Issued p base s t ra done) : Quic.TlsHash.RISCV64.link t = offset base ra := by
  simp [Quic.TlsHash.RISCV64.link,h.link]

end Quic.InitialDerive.RISCV64
