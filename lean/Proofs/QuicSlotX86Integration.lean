import Expected.QuicSlotX86Integration
import Proofs.QuicSlotX86Run
import Proofs.QuicSlotArithmetic
import Proofs.QuicSlotCall
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

private theorem candidateFits {s : Cpu} {kind size}
    (layout : StateLayout s kind size) (valid : InRange s) :
    Fits ⟨s.regs.r8, size⟩ ⟨.read, candidateAddr s, 4⟩ ∧
    Fits ⟨s.regs.r8, size⟩ ⟨.read, candidateAddr s + 4, 4⟩ := by
  obtain ⟨_, _, address, _, extent, slotSize⟩ := candidate_address kind _ _ _ _ _ size layout valid
  change (candidateAddr s).toNat = (s.regs.r8).toNat + (slot s).toNat at address
  change (candidateAddr s).toNat + (stride s).toNat ≤
    (s.regs.r8).toNat + size at extent
  have room : (candidateAddr s).toNat + 4 < 2^64 := by
    have limit := layout.stateExtent
    omega
  have updated : (candidateAddr s + 4).toNat = (candidateAddr s).toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  simp only [Fits, updated]
  omega

private theorem candidateSite {s : Cpu} {i : Nat} (site : i ∈ executionPath s)
    (which : i = 25 ∨ i = 30) : InRange s := by
  by_cases valid : InRange s
  · exact valid
  · rcases which with rfl | rfl <;> simp [executionPath, valid] at site

theorem data_regions : RegionsExpected := by
  intro base s kind size trace t admitted layout fetched
  obtain ⟨eq, _⟩ := (complete base s admitted).2 trace t fetched
  subst trace
  constructor
  · intro pc input output event address width seen
    obtain ⟨i, atSite, observation⟩ := List.mem_map.mp event
    have read := congrArg (fun x : Observation => x.2.1) observation
    rw [seen] at read
    change (expectedObservation base s i).2.1 = some (address, width) at read
    have sites : i ∈ [0,5,10,14,25,30,44] := by
      unfold expectedObservation at read
      split at read <;> simp_all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sites
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [expectedObservation] at read <;> rcases read with ⟨rfl, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · have valid := candidateSite atSite (Or.inl rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).1⟩
    · have valid := candidateSite atSite (Or.inr rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).2⟩
    · exact Or.inl ⟨by simp, rfl⟩
  · intro pc input output event address width seen
    obtain ⟨i, _, observation⟩ := List.mem_map.mp event
    have write := congrArg (fun x : Observation => x.2.2) observation
    rw [seen] at write
    by_cases stored : i = 39
    · simpa [expectedObservation, stored] using write.symm
    · simp [expectedObservation, stored] at write

theorem byte_effects : BytesExpected := by
  intro base s trace t admitted fetched
  unfold ByteEffects
  rw [(complete base s admitted).2 trace t fetched |>.2.1]
  constructor
  · intro i hi
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]
  · intro address apart
    exact Quic.Rd8.X86_64.writeOutput_frame _ _ _ _ apart

private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


theorem caller_continuation : CallerExpected := by
  intro p load s kind trace t executable _ link admitted fetched linked
  have effects := (complete load.actualEntry s admitted).2 trace t fetched |>.2
  have output : t.mem.readSize .q s.regs.r9 = desired s := by
    rw [effects.1]
    exact roundtrip_readSize_writeSize_q _ _ _
  obtain ⟨site, member, edgeKind, target, decoded, continued⟩ :=
    Registered.continued p load _ _ kind _ _ _ _ _ _ _ (t.mem.readSize .q) (desired s) linked output
  rw [effects.2.2.2.1]
  exact ⟨site, member, edgeKind, effects.2.2.1.trans link, target, decoded, continued⟩

end Quic.Slot.X86_64
