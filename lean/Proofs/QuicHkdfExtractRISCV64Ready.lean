import Proofs.QuicHkdfExtractRISCV64Bind
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Crypto.HKDFSHA256.RISCV64 (extract)
open Native (Match)
variable {c d : CPU}

abbrev salt (p : Placement) (s : RAMMachine) := input (view p s).byteAt (pointers s).salt
abbrev ikm (p : Placement) (s : RAMMachine) := input (view p s).byteAt (pointers s).ikm

theorem memWord (h : Match (scope p base s t perm) t c) (a : Addr) :
    c.mem.read64 a = rd p t a := by
  rw [← readValue_eight,← h.mirror.read]
  rfl

theorem ready (e : Entry p base s perm) (g : Entered p base s t) :
    Prepared (hmacPC base) (bottom s) (pointers s).dst (cpu p base t perm) (salt p s) (ikm p s) := by
  have h := matched (perm:=perm) g
  refine ⟨area e,⟨e.stackRead _,e.stackWrite _,e.outputWrite _⟩,
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),shaGrant e g,
    ?_,rfl,(reg2Eq g h).trans (stackAt s).symm,(reg10Eq g h).trans (stackSlot s 14).symm,
    (reg11Eq g h).trans (stackSlot s 21).symm,(reg12Eq g h).trans (stackSlot s 28).symm,
    reg13Eq g h,input_valid _ _,input_valid _ _,?_,?_,?_⟩
  · change ((cpu p base t perm).reg 1).toNat % 2 = 0
    rw [reg1Eq g h,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := e.aligned
    omega
  · rw [show atByte (bottom s) 1024 = atByte (stack s) 112 from stackSlot s 14]
    apply encoded
    · exact g.headers.salt.keep (fun _ _ => memWord h _)
    · rw [plus]
      exact g.first
  · rw [show atByte (bottom s) 1080 = atByte (stack s) 168 from stackSlot s 21]
    apply encoded
    · exact g.headers.ikm.keep (fun _ _ => memWord h _)
    · rw [plus]
      exact g.second
  · rw [show atByte (bottom s) 1136 = slot s 28 from stackSlot s 28,memWord h]
    exact g.capacity

end Quic.HkdfExtract.RISCV64
