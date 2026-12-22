import Proofs.QuicDeriveSecretRISCV64Enter

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem unchanged {scope : Nat → Prop} (h : Frame s t scope) (p : Placement)
    (a : Address) (sep : ¬scope (p.physical a).toNat) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.2 _ sep)

theorem Entered.spEq (h : Entered p base s t) : stackPointer t = stack s := by
  simp [stackPointer,h.sp]

theorem Entered.tlsEq (h : Entered p base s t) : tlsPointer t = tls s := by
  simp [tlsPointer,h.arg]

theorem Entered.linkEq (h : Entered p base s t) : link t = offset base 42 := by
  simp [link,h.ra]

theorem Entered.innerEq (h : Entered p base s t) : allowedWrites p t = inner p s := by
  unfold allowedWrites callerWrites frameBase
  rw [h.spEq,h.tlsEq]
  rfl

theorem Entered.tlsWord (h : Entered p base s t) (e : Entry p base s perm)
    (i : Nat) (hi : i ≤ 8160) :
    mappedBytes (view p t) (offset (tls s) i) 8 = mappedBytes (view p s) (offset (tls s) i) 8 := by
  apply mapped_agrees
  intro j hj
  rw [addOffset]
  exact unchanged h.frame p _ (e.tlsSep _ (by omega))

theorem Entered.countEq (h : Entered p base s t) (e : Entry p base s perm) :
    Native.countAt p t = count p s := by
  unfold Native.countAt count
  rw [h.tlsEq,BitVec.add_assoc]
  exact congrArg BitVec.toNat (h.tlsWord e 720 (by decide))

theorem Entered.layout (h : Entered p base s t) (e : Entry p base s perm) :
    TlsLayout p t (tlsPointer t + 704) (tlsPointer t + 616) := by
  rw [h.tlsEq]
  obtain ⟨a,b,c,d,f,g,k,l,m,n⟩ := e.layout
  refine ⟨a,b,c,d,f,Eq.trans (h.tlsWord e 704 (by decide)) g,?_,?_,m,n⟩
  · rw [BitVec.add_assoc] at k ⊢
    exact Eq.trans (h.tlsWord e 712 (by decide)) k
  · rw [BitVec.add_assoc] at l ⊢
    exact Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (h.tlsWord e 720 (by decide)))) l

theorem Entered.hashEntry (h : Entered p base s t) (e : Entry p base s perm) :
    Native.Entry p (hashPC base) t perm := by
  have lease := e.lease t h.frame h.spEq h.tlsEq
  refine ⟨⟨h.pc,e.hashAlign,e.hashEnd,?_,?_,?_,?_,?_,?_,?_,?_,h.layout e,?_,?_,?_,?_,lease.boundary⟩,
    h.init,lease.environment,e.shaAlign,e.shaEnd,?_,?_,lease.reads,lease.stores,
    lease.imageRead,lease.textExecute,lease.imageReadOnly⟩
  · intro i hi
    exact (unchanged h.frame p _ (fun q => e.hashSep i hi (.inl q))).trans (e.hashLoaded i hi)
  · rw [h.innerEq]
    exact fun i hi q => e.hashSep i hi (.inr (.inl q))
  · rw [h.spEq];exact h.sp
  · rw [h.spEq,stackNat e];have := e.spAligned;omega
  · rw [h.spEq,stackNat e];have := e.lower;omega
  · exact fun i hi => ⟨_,initializedSaved h.init hi⟩
  · have := e.extent
    rw [h.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega
  · rw [h.tlsEq];exact h.arg
  · rw [h.innerEq,h.tlsEq]
    intro i hi
    change ¬ inner p s (p.physical (offset (tls s) 704 + BitVec.ofNat 64 i)).toNat
    rw [addOffset]
    apply e.innerSep _ (by omega)
    rintro ⟨j,hj,eq⟩
    have := offsetInj (by omega) (by omega) eq
    omega
  · unfold frameBase
    rw [h.spEq,h.tlsEq]
    exact e.savedSep
  · rw [h.spEq,h.tlsEq]
    exact e.digestSep
  · rw [h.spEq]
    exact e.shaStack
  · intro i hi
    exact (unchanged h.frame p _ (fun q => e.shaSep i hi (.inl q))).trans (e.shaLoaded i hi)
  · rw [h.innerEq]
    exact fun i hi q => e.shaSep i hi (.inr (.inl q))

end Quic.DeriveSecret.RISCV64
