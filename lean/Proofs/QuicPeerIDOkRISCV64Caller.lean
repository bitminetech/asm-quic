import Proofs.QuicPeerIDOkRISCV64Prepare


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Native (Match inside)
attribute [local irreducible] Crypto.RISCV64.image callCode
variable {c d : CPU}

theorem caller (e : Entry p base s perm) (g : Entered p base s t) :
    CallerEntry (shaPC base) (cpu p base t perm) (message p s t) 152 := by
  let u := cpu p base t perm
  let bytes := (view p t).byteAt
  have h := matched (perm:=perm) g
  have l := e.lease _ g.frame
  have lower := e.lower
  have align := e.spAligned
  have lo := stackNat e
  have te := e.extent
  have al := e.aligned
  have input : (buf s).toNat = (stack s).toNat+112 := by
    exact offset_nat (stack s) 112 (by omega)
  have out : (digestPtr s).toNat = (stack s).toNat+272 :=
    offset_nat (stack s) 272 (by omega)
  have small : (message p s t).bytes.size ≤ 128 := by rw [count];exact e.hostBound
  have imageSep (a : Addr) (ha : inside a (shaPC base) Crypto.RISCV64.image.size) :
      ¬ inner p s (p.physical a).toNat := by
    obtain ⟨i,hi,rfl⟩ := Native.offset ha
    exact fun hit => e.shaSep _ hi (.inr hit)
  have inputSep (a : Addr) (ha : inside a (buf s) 152) :
      ¬ inner p s (p.physical a).toNat := by
    obtain ⟨i,hi,rfl⟩ := Native.offset ha
    change ¬ inner p s (p.physical (offset (stack s) 112 + BitVec.ofNat 64 i)).toNat
    rw [addOffset]
    exact e.outerSep _ (by omega) (by omega)
  refine ⟨⟨Nat.le_refl 24,by change 24 % 8 = 0; decide,by change 24 ≤ 152; decide,small⟩,by change 152 < 2^64; decide,
    Nat.le_refl 152,by omega,?_,?_,?_,?_,?_,?_,?_,?_,e.shaEnd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    payload g h,rfl,?_,e.shaAlign,l.imageRead bytes,l.textExecute bytes,l.imageReadOnly bytes⟩
  · rw [reg10Eq g h];omega
  · rw [reg11Eq g h];omega
  · rw [reg2Eq g h];omega
  · rw [reg2Eq g h];omega
  · rw [reg1Eq g h,offset,offset_nat _ _ (by omega)];omega
  · change (u.reg 10).toNat + 152 ≤ 2^64
    rw [reg10Eq g h];omega
  · change (u.reg 11).toNat + 32 ≤ 2^64
    rw [reg11Eq g h];omega
  · change (entryStack u).toNat + 480 ≤ 2^64
    rw [baseEq g h,BitVec.toNat_sub_of_le (show (480 : Addr) ≤ stack s from BitVec.le_def.mpr
      (show (480 : Addr).toNat ≤ (stack s).toNat by change 480 ≤ _;omega)),show (480 : Addr).toNat = 480 from rfl];omega
  · intro a pair
    simp only [callerOutput,callerInput,reg11Eq g h,reg10Eq g h] at pair
    exact inputSep a pair.2 (.inr (Native.owned p pair.1))
  · intro a pair
    simp only [callerOutput,callerStack,reg11Eq g h,baseEq g h] at pair
    obtain ⟨i,hi,rfl⟩ := Native.offset pair.1
    exact e.digestSep i hi (Native.owned p pair.2)
  · intro a pair
    simp only [callerOutput,reg11Eq g h] at pair
    exact imageSep a pair.2 (.inr (Native.owned p pair.1))
  · intro a pair
    simp only [callerStack,callerInput,baseEq g h,reg10Eq g h] at pair
    exact inputSep a pair.2 (.inl (Native.owned p pair.1))
  · intro a pair
    simp only [callerStack,baseEq g h] at pair
    exact imageSep a pair.2 (.inl (Native.owned p pair.1))
  · intro a ha
    simp only [callerInput,reg10Eq g h] at ha
    exact l.reads bytes a (.inl (.inl ha))
  · intro a ha
    simp only [callerStack,baseEq g h] at ha
    exact l.reads bytes a (.inr (.inl ha))
  · intro a ha
    simp only [callerStack,baseEq g h] at ha
    exact l.stores bytes a (.inl ha)
  · intro a ha
    simp only [callerOutput,reg11Eq g h] at ha
    exact l.stores bytes a (.inr ha)
  · have zero := header g h 0
    simp at zero
    exact zero.trans g.hdr.1
  · have off := header g h 8
    rw [buf,BitVec.add_assoc] at off
    exact off.trans g.hdr.2.1
  · rw [count]
    have n := header g h 16
    rw [buf,BitVec.add_assoc] at n
    exact n.trans g.hdr.2.2
  · intro i hi
    exact (h.mirror _).symm.trans ((view_agrees g.frame _
      (fun hit => e.shaSep _ hi hit)).trans (e.shaLoaded i hi))

#print axioms caller
end Quic.PeerIDOk.RISCV64
