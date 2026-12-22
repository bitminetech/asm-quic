import Proofs.QuicSendVNRISCV64Grant
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.Put24.Contract (Load)
open Quic.Action.Registered (address expectedReads expectedWrites)
open Quic.Action.RISCV64 (image)
variable {l : Load .linuxRV} {i j : Nat}

theorem actionSpot (e : Entry p base s perm)
    (h : (a,8) ∈ expectedWrites (keyAt p base s)) :
    a = slot s 18 ∨ ∃ i, 16 ≤ i ∧ i+8 ≤ (data p s).extent ∧ i%8 = 0 ∧
      a = offset (data p s).actions i := by
  unfold expectedWrites at h
  split at h
  next fit =>
    change 24+(data p s).count+(data p s).size ≤ (data p s).extent at fit
    have al := e.geometry.countAlign
    simp only [List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq,and_true] at h
    rcases h with ⟨j,hj,eq⟩ | eq | eq
    · change j < (data p s).size / 8 at hj
      exact .inr ⟨24+(data p s).count+8 * j,by omega,by omega,by omega,eq.symm⟩
    · exact .inr ⟨16,by decide,by omega,by decide,eq⟩
    · exact .inl eq
  next => simp at h

theorem actionWrite (e : Entry p base s perm)
    (h : (a,8) ∈ expectedWrites (keyAt p base s)) : writeAt p s a 8 := by
  rcases actionSpot e h with rfl | ⟨i,_,hi,al,rfl⟩
  · exact slotGrant p s (by decide)
  · exact .inr (.inr (.inr ⟨.inr rfl,i,hi,rfl,alignedOffset _ e.geometry.queueAlign _ al⟩))

theorem protect (e : Entry p base s perm)
    (sep : ∀ b, (b,8) ∈ expectedWrites (keyAt p base s) → ∀ j < 8, a ≠ offset b j) :
    protectedByte p base s (p.physical a).toNat := by
  rintro b hb ⟨j,hj,eq⟩
  exact sep b hb j hj (e.unique _ _ (writeScoped p (actionWrite e hb) hj)
    (BitVec.eq_of_toNat_eq eq)).symm

theorem slotProtection (e : Entry p base s perm) (hi : i < 18) (hj : j < 8) :
    protectedByte p base s (p.physical (offset (slot s i) j)).toNat := by
  apply protect e
  intro b hb k hk eq
  rcases actionSpot e hb with rfl | ⟨n,_,hn,_,rfl⟩
  · unfold slot at eq
    rw [plus,plus] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  · have sep := (e.stackSep (e.geometry.queue.word n hn k hk).1).1
    apply sep
    rw [show offset (data p s).actions n + BitVec.ofNat 64 k = offset (slot s i) j from eq.symm]
    exact slotOwn p s (by omega) hj

theorem listProtection (e : Entry p base s perm) (hj : j < 8) :
    protectedByte p base s (p.physical (offset (data p s).actions j)).toNat := by
  apply protect e
  intro b hb k hk eq
  have used := e.geometry.used
  rcases actionSpot e hb with rfl | ⟨n,lo,hn,_,rfl⟩
  · have sep := (e.stackSep (e.geometry.queue.get j (by omega)).1).1
    apply sep
    rw [eq]
    exact slotOwn p s (by decide) hk
  · have bound := e.geometry.queue.bound
    rw [plus] at eq
    have same := congrArg BitVec.toNat eq
    unfold offset at same
    rw [offset_nat _ _ (by omega),offset_nat _ _ (by omega)] at same
    omega

theorem inputProtection (e : Entry p base s perm) {w : Nat}
    (h : (a,w) ∈ expectedReads .linuxRV (keyAt p base s))
    (ne : a ≠ address (keyAt p base s).actions 16) (hj : j < w) :
    protectedByte p base s (p.physical (address a j)).toNat := by
  simp only [expectedReads,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 from rfl,
    show (0 : Nat) = 8 ↔ False by decide,if_false,List.append_nil,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with (⟨eq,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | h
  · exact (ne eq).elim
  · exact listProtection e hj
  · change protectedByte p base s (p.physical (address (address (stack s+128) 8) j)).toNat
    rw [show address (stack s+128) 8 = slot s 17 by rw [address,BitVec.add_assoc];rfl]
    exact slotProtection e (by decide) hj
  · split at h
    next =>
      simp only [List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact slotProtection e (i:=16) (by decide) hj
    next => simp at h

end Quic.SendVN.RISCV64
