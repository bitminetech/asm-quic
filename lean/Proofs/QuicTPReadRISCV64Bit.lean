import Proofs.QuicTPReadRISCV64DuplicateSites

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

def duplicateLog (b : Buffers) : List Event :=
  [⟨address b.entry 260,fetchWidth (address b.entry 260) 260,[]⟩,
   ⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[]⟩,
   ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped .linuxRV a.b (duplicateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 260)
    (by change 260 + _ ≤ 1088;have := (fw 260).2;omega) (fw 260).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 1088;have := (fw 262).2;omega) (fw 262).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 1088;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 1088;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  exact .empty

theorem sllReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SLL).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x <<< (Sail.BitVec.extractLsb y 5 0).toNat))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sll {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SLL)) :
    let t := regStep load.actualEntry off s dst (x <<< (Sail.BitVec.extractLsb y 5 0).toNat)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact sllReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem orReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .OR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ||| y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_or {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact orReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem shiftedBit (id : Varint) (known : id.val ≤ 16) :
    1#64 <<< (Sail.BitVec.extractLsb (BitVec.ofNat 64 id.val) 5 0).toNat = bit id.val := by
  have short : ∀ i : Fin 17,
      1#64 <<< (Sail.BitVec.extractLsb (BitVec.ofNat 64 i.val) 5 0).toNat = bit i.val := by
    decide +kernel
  exact short ⟨id.val,by omega⟩

end Quic.TPRead.RISCV64
