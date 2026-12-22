import Proofs.QuicExpandLabelRISCV64Bind
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract.RISCV64 (Loaded)
local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand
open Native (Match)
variable {c d : CPU}


open Crypto.HKDFSHA256.RISCV64 (expandCode)

theorem textFree (e : Entry p base s perm) (a : Addr) (code : expandCode (hmacPC base) a) :
    ¬ within (bottom s) 1520 a := by
  have body (r : Routine) (hr : r ∈ bodies)
      (hit : Native.inside a (routinePC base r) r.image.size) :
      ¬ within (bottom s) 1520 a := by
    obtain ⟨i,hi,rfl⟩ := Native.offset hit
    exact fun h => ((e.routines r hr).2.2.1 i hi).2 (.inl (Native.owned p h))
  rcases code with hit|hit|hit|hit
  · exact body expandRoutine (by simp [bodies]) hit
  · exact body Crypto.HMACSHA256.RISCV64.key (by simp [bodies]) hit
  · exact body Crypto.HMACSHA256.RISCV64.finish (by simp [bodies]) hit
  · obtain ⟨i,hi,rfl⟩ := Native.offset
      (show Native.inside a (shaPC base) Crypto.RISCV64.image.size from hit)
    exact fun h => e.shaSep i hi (.inl (Native.owned p h))

theorem memWord (h : Match (scope p base s t perm) t c) (a : Addr) :
    c.mem.read64 a = rd p t a := by
  rw [← readValue_eight,← h.mirror.read]
  rfl

theorem staged (g : Entered p base s t) (e : Entry p base s perm) :
    Staged (bottom s) 1040 (cpu p base t perm).mem (parameters p s) := by
  have h := matched (perm:=perm) g
  have hd := g.data.payload.secret.header
  refine ⟨e.buffers.valid,?_,?_,?_,?_,?_⟩
  · rw [show atByte (bottom s) 1040 = atByte (stack s) 112 from stackSlot s 14]
    apply pack (xs:=collect (view p s).byteAt (pointers s).secret 32)
    · rw [memWord h];exact hd.size
    · rw [memWord h];exact hd.off
    · rw [memWord h,collect_size];exact hd.len
    · rw [collect_size,plus];exact g.data.payload.secret.data
  · rw [show atByte (bottom s) (1040+56) = atByte (stack s) 168 from stackSlot s 21]
    apply pack (xs:=encode (parameters p s))
    · rw [memWord h];exact g.data.capacity
    · rw [memWord h,show atByte (stack s) 168+8 = slot s 22 from plus _ _ 8]
      exact g.data.start
    · rw [memWord h,show atByte (stack s) 168+16 = slot s 23 from plus _ _ 16,size]
      exact g.data.count
    · rw [size,plus];exact g.data.payload.info
  · rw [memWord h,show atByte (bottom s) (1040+160) = slot s 34 from stackSlot s 34,g.data.length]
    change _ = BitVec.ofNat 64 (pointers s).length.toNat
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [memWord h,show atByte (bottom s) (1040+168) = slot s 35 from stackSlot s 35]
    exact g.data.scratch
  · rw [memWord h,show atByte (bottom s) (1040+376) = slot s 61 from stackSlot s 61]
    exact g.data.output

theorem ready (e : Entry p base s perm) (g : Entered p base s t) :
    Prepared (hmacPC base) (bottom s) (cpu p base t perm) (parameters p s) := by
  have h := matched (perm:=perm) g
  refine ⟨total e,staged g e,(reg2Eq g h).trans (stackAt s).symm,?_,
    (reg10Eq g h).trans (stackSlot s 14).symm,(reg11Eq g h).trans (stackSlot s 21).symm,
    (reg12Eq g h).trans (stackSlot s 34).symm,(reg13Eq g h).trans (stackSlot s 35).symm,
    (reg14Eq g h).trans (stackSlot s 61).symm,rfl,grant e g _ (by simp [bodies]),
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),shaGrant e g,
    textFree e,e.stackRead _,e.stackWrite _⟩
  rw [reg1Eq g h,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  have := e.aligned
  omega

#print axioms ready
end Quic.ExpandLabel.RISCV64
