import Proofs.QuicTPReadX86DuplicateSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

def duplicateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+423,5,[]⟩,
   ⟨b.entry+428,3,[]⟩,
   ⟨b.entry+431,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+435,6,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped os.profile a.b (duplicateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 423)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 431)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8))
      (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 435)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.V3.X86_64 (readShifted shiftedAmbient shiftedRunning shiftedMemory)
open Quic.Vget.X86_64 (allOnes)

theorem shiftedBit (s : Cpu) (known : id.val ≤ 16)
    (one : s.regs.rax = 1) (key : s.regs.rcx = BitVec.ofNat 64 id.val) :
    (duplicateOp1 s).regs = {s.regs with rax := bit id.val} := by
  rw [duplicateOp1,readShifted]
  have ct : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = id.val := by
    have rcxNat : s.regs.rcx.toNat = id.val := by rw [key,number_nat]
    simp only [Flags.shiftCount,Cpu.getReg,Regs.get,Value.trunc,Size.mask,
      Bool.false_eq_true,if_false,BitVec.toNat_setWidth,BitVec.toNat_and,rcxNat]
    change (((id.val &&& (2^8 - 1)) % 2^8) % 64) = id.val
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : id.val < 2^8),
      Nat.mod_eq_of_lt (by omega : id.val < 2^8),Nat.mod_eq_of_lt (by omega : id.val < 64)]
  rw [ct]
  simp [Value.writeView,Value.trunc,Size.mask,allOnes,Regs.get,Regs.set,one,bit]

theorem duplicateFlag (id : Varint) (known : id.val ≤ 16) (q : Pending) (f : Flags) (af : Bool) :
    Cc.ne.eval (Flags.logic .q (mask q.seen &&& bit id.val) af f) = decide (id.val ∈ q.seen) := by
  have eq (v : Address) : Cc.ne.eval (Flags.logic .q v af f) = decide (v ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]
    try rfl
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ne_eq,test_mask _ _ known]
  simp

end Quic.TPRead.X86_64
