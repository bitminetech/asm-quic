import Proofs.QuicMessageHashRISCV64Loop

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem lenGrant (s : RAMMachine) : writeAt s (tls s+720) 8 := .inl ⟨rfl,.inr rfl⟩

theorem lenAligned (e : Entry p base s perm) : (tls s+720).toNat % 8 = 0 := by
  have h := e.layout.1
  have := e.tlsEnd
  change (tls s + BitVec.ofNat 64 704).toNat % 8 = 0 at h
  change (tls s + BitVec.ofNat 64 720).toNat % 8 = 0
  rw [offset_nat _ _ (by omega)] at h
  rw [offset_nat _ _ (by omega)]
  omega

theorem addLen (s : RAMMachine) (i : Nat) : offset (tls s+720) i = offset (tls s) (720 + i) :=
  addOffset _ 720 i

theorem outsideOutput (e : Entry p base s perm) (h : ¬region (tls s) 720 44 a) :
    ¬ owns p (tls s+720) 44 (p.physical a).toNat := by
  rintro ⟨j,hj,eq⟩
  apply h
  refine ⟨j,hj,?_⟩
  have same : p.physical (offset (tls s+720) j) = p.physical a := BitVec.eq_of_toNat_eq eq
  by_cases low : j < 8
  · rw [← addLen]
    exact (e.unique _ _ 8 (lenGrant _) j low same).symm
  rw [addLen] at same
  have key : 720+j = 728+(j-8) := by omega
  rw [key] at same ⊢
  have z : ∀ v : Address, offset v 0 = v := by simp [offset]
  have grant := byteGrant s (show j-8 < 36 by omega)
  have hit := e.unique _ a 1 grant 0 (by decide) (by rw [z];exact same)
  rw [z] at hit
  exact hit.symm

theorem lengthBytes (e : Entry p base s perm) (next : Address) (t : RAMMachine) :
    Matches (view p (store p t next (tls s+720) 8 36)).byteAt (tls s) 720 lengthWord := by
  intro i hi
  change i < 8 at hi
  have eq := mapped_octet (view p (store p t next (tls s+720) 8 36)) (tls s+720) i hi
  rw [storedWord e (lenGrant _) 36] at eq
  rw [← addLen,offset,← eq]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure Written (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 148
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  effect : Effect (view p s).byteAt (view p t).byteAt (tls s) (count p s)

theorem committed (e : Entry p base s perm) (h : StateAt p base s t 144 36) {next : Address}
    (pos : At p base s (store p t next (tls s+720) 8 36) 148) :
    Written p base s (store p t next (tls s+720) 8 36) := by
  have ch : Change (view p t).byteAt (view p (store p t next (tls s+720) 8 36)).byteAt (tls s) 720 8 := by
    intro b hb
    apply outside e (lenGrant _)
    intro i hi eq
    exact hb ⟨i,hi,eq.trans (addLen s i)⟩
  obtain ⟨src,dst,_⟩ := finish h.progress ch
  refine ⟨pos,h.sp.stored,?_,src,lengthBytes e _ _,dst,?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.slots i hi)
    apply mapped_agrees
    intro j hj
    apply outside e (lenGrant _)
    intro k hk eq
    exact slotNotTLS e hi hj (by omega) (eq.trans (addLen _ k))
  · rintro _ hd ho ⟨i,hi,rfl⟩
    apply unchanged pos.frame
    rintro (q|q|q)
    · exact e.tlsSep i hi q
    · exact e.innerSep i hi hd q
    · exact outsideOutput e ho q

def exitLog (base a : Address) := [quiet base 122,quiet base 140,wr base 144 (a+720) 8]

theorem commitPath (e : Entry p base s perm) (h : CopyAt p base s t 32) :
    ∃ u, Path base t (exitLog base (tls s)) u ∧ Written p base s u := by
  have b := h.state.pos.branch e h.size (valid 12 (by decide)) .eq 18 site122
    (dest:=140) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  have take : Quic.HeapFree.RISCV64.Condition.eq.holds (BitVec.ofNat 64 (32-32)) 0 = true := rfl
  simp only [take,if_true] at b
  obtain ⟨p122,a140⟩ := b
  have h140 := h.state.jump a140
  obtain ⟨p140,a144⟩ := h140.pos.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 36 site140
  have h144 := h140.setReg a144 (by decide) (by decide)
  obtain ⟨p144,a148⟩ := h144.pos.store8 e h144.bp (written a144 (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 5 (by decide))) 720 site144
    (d:=tls s+720) rfl (lenGrant s) (lenAligned e)
  simp only [observe,reg18 h144.bp] at p144
  exact ⟨_,p122.trans (p140.trans p144),committed e h144 a148⟩

end Quic.MessageHash.RISCV64
