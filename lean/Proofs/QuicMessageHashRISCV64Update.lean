import Proofs.QuicMessageHashRISCV64Resume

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

variable {off off' i j k n : Nat} {next v x : Address}

theorem slotNotTLS (e : Entry p base s perm) (hi : i < 13) (hj : j < 8) (hk : k < 8168) :
    offset (slot s i) j ≠ offset (tls s) k := by
  intro eq
  have own := slotOwn p s (by omega : i < 16) hj
  rw [eq] at own
  exact e.tlsSep _ hk own

theorem byteGrant (s : RAMMachine) (hk : k < 36) :
    writeAt s (offset (tls s) (728+k)) 1 := .inr ⟨rfl,k,hk,rfl⟩

theorem StateAt.setReg (h : StateAt p base s t off n)
    (pos : At p base s (set t next k v) off')
    (d : xreg 2 ≠ xreg k) (b : xreg 18 ≠ xreg k) :
    StateAt p base s (set t next k v) off' n :=
  ⟨pos,h.sp.keep d,h.bp.keep b,h.slots,h.progress⟩

theorem StateAt.jump (h : StateAt p base s t off n)
    (pos : At p base s (jumped t next v) off') :
    StateAt p base s (jumped t next v) off' n :=
  ⟨pos,h.sp.jump,h.bp.jump,h.slots,h.progress⟩

theorem StateAt.skip (h : StateAt p base s t off n)
    (pos : At p base s (skipped t next) off') :
    StateAt p base s (skipped t next) off' n :=
  ⟨pos,h.sp.skip,h.bp.skip,h.slots,h.progress⟩

theorem StateAt.save (h : StateAt p base s t off n) (e : Entry p base s perm)
    (pos : At p base s (store p t next (slot s i) 8 v) off') (lo : 13 ≤ i) (hi : i < 16)
    (hn : n ≤ 36) :
    StateAt p base s (store p t next (slot s i) 8 v) off' n := by
  refine ⟨pos,h.sp.stored,h.bp.stored,h.slots.save e lo hi,?_,?_,fun _ _ => rfl⟩
  · intro j hj
    rw [hashLen] at hj
    rw [outside e (slotGrant s hi)]
    · exact h.progress.source j (by simpa)
    · intro k hk eq
      have own := slotOwn p s hi hk
      rw [← eq] at own
      exact e.tlsSep _ (by omega) own
  · intro j hj
    rw [outside e (slotGrant s hi)]
    · exact h.progress.done j hj
    · intro k hk eq
      have own := slotOwn p s hi hk
      rw [← eq] at own
      exact e.tlsSep _ (by omega) own

theorem byteOutside (e : Entry p base s perm) (hn : n < 36) {d : BitVec 8}
    (ne : b ≠ offset (tls s) (728+n)) :
    (view p (store p t next (offset (tls s) (728+n)) 1 d)).byteAt b = (view p t).byteAt b := by
  apply outside e (byteGrant s hn)
  intro i hi
  obtain rfl : i = 0 := by omega
  simpa [offset] using ne

theorem Slots.putByte (h : Slots p s t 13) (e : Entry p base s perm) (hn : n < 36) {d : BitVec 8} :
    Slots p s (store p t next (offset (tls s) (728+n)) 1 d) 13 := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  apply mapped_agrees
  intro j hj
  exact byteOutside e hn (slotNotTLS e hi hj (by omega))

theorem StateAt.putByte (h : StateAt p base s t off n) (e : Entry p base s perm) {d : BitVec 8}
    (pos : At p base s (store p t next (offset (tls s) (728+n)) 1 d) off')
    (hn : n < 36) (val : d = (replace (original p s))[n]!.toBitVec) :
    StateAt p base s (store p t next (offset (tls s) (728+n)) 1 d) off' (n+1) := by
  have pr := h.progress.one hn (t:=(view p (store p t next (offset (tls s) (728+n)) 1 d)).byteAt)
    (fun _ ne => byteOutside e hn ne) ((storedByte _ _ _ _ _).trans val)
  exact ⟨pos,h.sp.stored,h.bp.stored,h.slots.putByte e hn,pr.source,pr.done,fun _ _ => rfl⟩

theorem StateAt.copyByte (h : StateAt p base s t off (4+k)) (e : Entry p base s perm)
    (pos : At p base s (store p t next (offset (tls s) (732+k)) 1
      ((view p t).byteAt (offset (tls s) (616+k)))) off') (hk : k < 32) :
    StateAt p base s (store p t next (offset (tls s) (732+k)) 1
      ((view p t).byteAt (offset (tls s) (616+k)))) off' (4+(k+1)) := by
  rw [show 732+k = 728+(4+k) by omega] at pos ⊢
  apply h.putByte e pos (by omega)
  rw [h.progress.source k (by simp;omega),replace,
    getElem!_pos (header ++ hashed (original p s)) (4+k) (by simp [header];omega),
    List.getElem_append_right (by simp [header])]
  simp [header,getElem!_pos (hashed (original p s)) k (by simp;omega)]

end Quic.MessageHash.RISCV64
