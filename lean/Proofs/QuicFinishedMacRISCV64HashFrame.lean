import Proofs.QuicFinishedMacRISCV64HashSetup

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def inner (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1520 i ∨ owns p (tls s+616) 32 i

theorem innerScope (h : inner p s i) : writes p s i := by
  rcases h with ⟨j,hj,eq⟩|h
  · exact .inl ⟨j,by omega,eq⟩
  · exact .inr (.inr h)

theorem Entered.innerScope (r : Entered p base s t) (h : allowedWrites p t i) : inner p s i := by
  unfold allowedWrites callerWrites frameBase at h
  rw [r.held.spEq,r.tlsEq] at h
  have l : stack s - 112 = offset (bottom s) 1408 := by
    change stackPointer s - 400 - 112 = stackPointer s - 1920 + 1408
    bv_omega
  have m : stack s - 592 = offset (bottom s) 928 := by
    change stackPointer s - 400 - 592 = stackPointer s - 1920 + 928
    bv_omega
  rw [l,m] at h
  rcases h with ⟨j,hj,eq⟩|⟨j,hj,eq⟩|h
  · rw [addOffset] at eq
    exact .inl ⟨1408+j,by omega,eq⟩
  · rw [addOffset] at eq
    exact .inl ⟨928+j,by omega,eq⟩
  · exact .inr h

theorem innerSame (e : Entry p base s perm) (f : Frame t u (inner p s))
    (low : ¬within (bottom s) 1520 a) (far : ¬within (tls s+616) 32 a) :
    (view p u).byteAt a = (view p t).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply f.2
  intro w
  rcases w with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · have same := e.unique a _ (.inl ⟨j,by omega,eq⟩) (BitVec.eq_of_toNat_eq eq.symm)
    apply low
    rw [same]
    change within (bottom s) 1520 (atByte (bottom s) j)
    rw [within,(total e).index (by omega)]
    omega
  · have same := e.unique a _ (.inr (.inr ⟨j,hj,eq⟩)) (BitVec.eq_of_toNat_eq eq.symm)
    apply far
    rw [same]
    exact (digestRange e.buffers hj).2 |> fun hit => by
      change within (tls s+616) 32 (offset (tls s) (616+j)) at hit
      rw [← addOffset (tls s) 616 j] at hit
      exact hit

theorem localSame (e : Entry p base s perm) (f : Frame t u (inner p s)) (hi : i < 400) :
    (view p u).byteAt (offset (stack s) i) = (view p t).byteAt (offset (stack s) i) := by
  rw [localAddr]
  apply innerSame e f
  · change ¬within (bottom s) 1520 (atByte (bottom s) (1520 + i))
    rw [within,(total e).index (by omega)]
    omega
  · intro hit
    have fit := e.buffers.tls.bound
    change (tls s).toNat + 8168 ≤ 2^64 at fit
    have loc : (tls s+616).toNat = (tls s).toNat+616 := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
      · rfl
      · change (tls s).toNat + 616 < 2^64;omega
    apply e.buffers.tls.apart _ _ ((total e).absolute (i:=1520 + i) (by omega))
    change within (tls s) 8168 (offset (bottom s) (1520 + i))
    unfold within at hit ⊢
    omega

end Quic.FinishedMac.RISCV64
