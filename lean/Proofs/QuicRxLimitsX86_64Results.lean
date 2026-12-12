import Proofs.QuicRxLimitsX86_64Plan
import Proofs.QuicRxLimitsX86_64Walk
import Proofs.QuicRxLimitsReference

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.X86_64

open X86 Baseline

private theorem read8_outside (m : Mem) (a b v : Word)
    (apart : ∀ i < 8, b ≠ address a i) :
    (m.writeSize .q a v).read b = m.read b :=
  memoryOther m a b v 8 apart

private theorem read64_outside (m : Mem) (a b v : Word)
    (apart : ∀ i j, i < 8 → j < 8 → address b i ≠ address a j) :
    (m.writeSize .q a v).readSize .q b = m.readSize .q b :=
  wordOther m b a v (fun i hi j hj => apart i j hi hj)

theorem modified_word (p : Public) (m : Mem) :
    (modifiedMemory p m).readSize .q p.buffers.output =
      (reference p.state p.request).decision.transportError := by
  unfold modifiedMemory
  rw [roundtrip_readSize_writeSize_q, wordOutcome_eq_reference]

private theorem addressed (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  unfold address
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem state_byte_apart (p : Public) (a : Address)
    (noWrite : ∀ r ∈ mutableWords p, ¬ r.Contains a)
    (loc : Region)
    (hLoc : loc ∈ mutableWords p)
    (hValid : loc.Valid) (width : loc.size = 8) :
    ∀ i < 8, a ≠ address loc.base i := by
  intro i hi eq
  exact noWrite loc hLoc (eq ▸ inside_offset loc hValid (by omega))

private theorem subregion_valid (r : Region) (ok : r.Valid) {off width : Nat}
    (width_ok : 0 < width) (inside : off + width ≤ r.size) :
    (Region.mk (address r.base off) width).Valid :=
  have h := fits_offset r ok inside width_ok
  Nat.le_trans h.2 ok

theorem modified_frame (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (a : Address) (noOutput : ¬ p.buffers.outputRegion.Contains a)
    (noState : ∀ r ∈ mutableWords p, ¬ r.Contains a) :
    (modifiedMemory p m).read a = m.read a := by
  have outputOff : ∀ i < 8, a ≠ address p.buffers.output i :=
    fun i hi eq => noOutput (eq ▸ inside_offset p.buffers.outputRegion g.outputValid hi)
  have s320 : (Region.mk (address p.buffers.stream 320) 8).Valid :=
    subregion_valid p.buffers.streamRegion g.streamValid (by decide) (by change _ ≤ 352; decide)
  have s328 : (Region.mk (address p.buffers.stream 328) 8).Valid :=
    subregion_valid p.buffers.streamRegion g.streamValid (by decide) (by change _ ≤ 352; decide)
  have c2136 : (Region.mk (address p.buffers.connection 2136) 8).Valid :=
    subregion_valid p.buffers.connectionRegion g.connectionValid (by decide) (by change _ ≤ 2520; decide)
  have apart320 := state_byte_apart p a noState _ (by simp [mutableWords, streamSeenOffset]) s320 rfl
  have apart328 := state_byte_apart p a noState _ (by simp [mutableWords, streamFinalOffset]) s328 rfl
  have apart2136 := state_byte_apart p a noState _ (by simp [mutableWords, connectionSeenOffset]) c2136 rfl
  unfold modifiedMemory
  try dsimp only
  rw [read8_outside _ _ _ _ outputOff]
  split
  · rw [read8_outside _ _ _ _ apart328]
    split
    · rw [read8_outside _ _ _ _ apart2136, read8_outside _ _ _ _ apart320]
    · rfl
  · split
    · rw [read8_outside _ _ _ _ apart2136, read8_outside _ _ _ _ apart320]
    · rfl

theorem modified_rejected (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (a : Address) (inSlots : p.buffers.streamRegion.Contains a ∨
      p.buffers.connectionRegion.Contains a)
    (rejected : (reference p.state p.request).decision ≠ .accepted) :
    (modifiedMemory p m).read a = m.read a := by
  have fromStream := (List.pairwise_cons.mp g.separate).1 p.buffers.outputRegion (by simp)
  have fromConnection := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    p.buffers.outputRegion (by simp)
  have noOutput : ¬ p.buffers.outputRegion.Contains a :=
    inSlots.elim (fromStream a) (fromConnection a)
  unfold modifiedMemory
  simp only [wordOutcome_eq_reference, rejected, false_and, if_false]
  apply read8_outside
  exact fun _ hi eq => noOutput (eq ▸ inside_offset _ g.outputValid hi)

private theorem apart_regions {r q : Region} (rv : r.Valid) (qv : q.Valid)
    {a b : Address} (af : Fits r a 8) (bf : Fits q b 8) (apart : r.Disjoint q) :
    ∀ i j, i < 8 → j < 8 → address a i ≠ address b j := by
  intro i j hi hj eq
  exact apart _ (fits_contains r rv af hi) (eq.symm ▸ fits_contains q qv bf hj)

private theorem same_base_apart (base : Address) (u v : Nat) (small : u + 8 < 2^64)
    (small' : v + 8 < 2^64) (apart : u + 8 ≤ v ∨ v + 8 ≤ u) :
    ∀ i j, i < 8 → j < 8 → address (address base u) i ≠ address (address base v) j := by
  intro i j hi hj eq
  rw [addressed, addressed] at eq
  unfold address at eq
  have heq := congrArg (fun a => a - base) eq
  have offsets : BitVec.ofNat 64 (u+i) = BitVec.ofNat 64 (v+j) := by
    have h (w : Word) : base + w - base = w := by bv_omega
    simp only [h] at heq
    exact heq
  have vals := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show u+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show v+j < 2^64 by omega)] at vals
  omega

private theorem write_streamSeen (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (val : Word) :
    readState ((m.writeSize .q (address p.buffers.stream 320) val).readSize .q) p.buffers =
      {readState (m.readSize .q) p.buffers with streamSeen := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset, roundtrip_readSize_writeSize_q]
  rw [read64_outside _ _ (address p.buffers.stream 328) _
    (same_base_apart _ 328 320 (by decide) (by decide) (by decide))]
  rw [read64_outside _ _ (address p.buffers.stream 336) _
    (same_base_apart _ 336 320 (by decide) (by decide) (by decide))]
  rw [read64_outside _ _ (address p.buffers.connection 2136) _
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]
  rw [read64_outside _ _ (address p.buffers.connection 2128) _
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]

private theorem write_streamFinal (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (val : Word) :
    readState ((m.writeSize .q (address p.buffers.stream 328) val).readSize .q) p.buffers =
      {readState (m.readSize .q) p.buffers with streamFinal := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset, roundtrip_readSize_writeSize_q]
  rw [read64_outside _ _ (address p.buffers.stream 320) _
    (same_base_apart _ 320 328 (by decide) (by decide) (by decide))]
  rw [read64_outside _ _ (address p.buffers.stream 336) _
    (same_base_apart _ 336 328 (by decide) (by decide) (by decide))]
  rw [read64_outside _ _ (address p.buffers.connection 2136) _
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]
  rw [read64_outside _ _ (address p.buffers.connection 2128) _
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]

private theorem write_connectionSeen (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (val : Word) :
    readState ((m.writeSize .q (address p.buffers.connection 2136) val).readSize .q) p.buffers =
      {readState (m.readSize .q) p.buffers with connectionSeen := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset, roundtrip_readSize_writeSize_q]
  rw [read64_outside _ _ (address p.buffers.stream 320) _
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ _ (address p.buffers.stream 328) _
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ _ (address p.buffers.stream 336) _
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ _ (address p.buffers.connection 2128) _
    (same_base_apart _ 2128 2136 (by decide) (by decide) (by decide))]

private theorem write_output (os : OS) (p : Public) (g : Geometry os.profile p)
    (m : Mem) (val : Word) :
    readState ((m.writeSize .q p.buffers.output val).readSize .q) p.buffers = readState (m.readSize .q) p.buffers := by
  have hs := (List.pairwise_cons.mp g.separate).1 p.buffers.outputRegion (by simp)
  have hc := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    p.buffers.outputRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  have ofit : Fits p.buffers.outputRegion p.buffers.output 8 := by
    change p.buffers.output.toNat ≤ p.buffers.output.toNat ∧
      p.buffers.output.toNat + 8 ≤ p.buffers.output.toNat + 8
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset]
  rw [read64_outside _ _ (address p.buffers.stream 320) _
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ _ (address p.buffers.stream 328) _
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ _ (address p.buffers.stream 336) _
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ _ (address p.buffers.connection 2136) _
    (apart_regions g.connectionValid g.outputValid (cf _ (by decide)) ofit hc)]
  rw [read64_outside _ _ (address p.buffers.connection 2128) _
    (apart_regions g.connectionValid g.outputValid (cf _ (by decide)) ofit hc)]

theorem modified_state (os : OS) (p : Public) (g : Geometry os.profile p) (m : Mem)
    (stateEq : readState (m.readSize .q) p.buffers = p.state) :
    readState ((modifiedMemory p m).readSize .q) p.buffers = (reference p.state p.request).state := by
  rw [← wordOutcome_eq_reference]
  unfold modifiedMemory
  try dsimp only
  rw [write_output os p g]
  unfold wordOutcome
  try dsimp only
  split
  · simpa using stateEq
  · split
    · simpa using stateEq
    · split
      · simpa using stateEq
      · by_cases advance : advances p.state p.request <;>
          by_cases terminal : p.request.declaresFinal ≠ 0
        all_goals first | simp only [if_pos terminal] | simp only [if_neg terminal] | skip
        all_goals simp only [eq_self, true_and, advance,
          terminal, if_true, if_false, write_streamSeen os p g, write_streamFinal os p g,
          write_connectionSeen os p g, stateEq]
        all_goals try rw [if_pos terminal]
        all_goals try simp only [write_streamFinal os p g, write_streamSeen os p g,
          write_connectionSeen os p g, stateEq]
        all_goals rfl

theorem observed_site_inside (os : OS) (p : Public) (g : Geometry os.profile p)
    {i : Nat} (hi : i < 40) : Fits (codeRegion os.profile p) (site p.entry i) (fetchWidth i) := by
  have all (j : Fin 40) : offsets[j.val]! + fetchWidth j.val ≤ 148 ∧ 0 < fetchWidth j.val :=
    (by decide +kernel : ∀ j : Fin 40,
      offsets[j.val]! + fetchWidth j.val ≤ 148 ∧ 0 < fetchWidth j.val) j
  have size : imageExtent os.profile = 148 := by cases os <;> rfl
  apply fits_offset _ g.codeValid
  · change offsets[i]! + fetchWidth i ≤ imageExtent os.profile
    rw [size]
    exact (all ⟨i, hi⟩).1
  · exact (all ⟨i, hi⟩).2

theorem observed_allowed (os : OS) (p : Public) (g : Geometry os.profile p)
    {i : Nat} (hi : i < 40) : Allowed os.profile p (expectedObservation p i) := by
  have instruction := observed_site_inside os p g hi
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  have rf8 : Fits p.buffers.requestRegion (address p.buffers.request 8) 8 :=
    fits_offset _ g.requestValid (by change _ ≤ 16; decide) (by decide)
  have rf0 : Fits p.buffers.requestRegion p.buffers.request 8 := by
    simpa [address] using (fits_offset p.buffers.requestRegion g.requestValid
      (off := 0) (w := 8) (by change _ ≤ 16; decide) (by decide))
  have ofit : Fits p.buffers.outputRegion p.buffers.output 8 := by
    change p.buffers.output.toNat ≤ p.buffers.output.toNat ∧
      p.buffers.output.toNat + 8 ≤ p.buffers.output.toNat + 8
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have stack : Fits ⟨p.stack, os.profile.stack⟩ p.stack 8 := by
    cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  unfold expectedObservation
  split
  · exact ⟨instruction, Or.inr (Or.inr (Or.inl rf0)), trivial⟩
  · exact ⟨instruction, Or.inr (Or.inr (Or.inl rf8)), trivial⟩
  · exact ⟨instruction, Or.inl (sf 328 (by decide)), trivial⟩
  · exact ⟨instruction, Or.inl (sf 320 (by decide)), trivial⟩
  · exact ⟨instruction, Or.inl (sf 336 (by decide)), trivial⟩
  · exact ⟨instruction, Or.inr (Or.inl (cf 2136 (by decide))), trivial⟩
  · exact ⟨instruction, Or.inr (Or.inl (cf 2128 (by decide))), trivial⟩
  · refine ⟨instruction, trivial, Or.inr ⟨⟨address p.buffers.stream 320, 8⟩, ?_, ?_⟩⟩
    · simp [mutableWords, streamSeenOffset]
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · refine ⟨instruction, trivial, Or.inr ⟨⟨address p.buffers.connection 2136, 8⟩, ?_, ?_⟩⟩
    · simp [mutableWords, connectionSeenOffset]
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · refine ⟨instruction, trivial, Or.inr ⟨⟨address p.buffers.stream 328, 8⟩, ?_, ?_⟩⟩
    · simp [mutableWords, streamFinalOffset]
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨instruction, trivial, Or.inl ofit⟩
  · exact ⟨instruction, Or.inr (Or.inr (Or.inr stack)), trivial⟩
  · exact ⟨instruction, trivial, trivial⟩

end Quic.RxLimits.X86_64
