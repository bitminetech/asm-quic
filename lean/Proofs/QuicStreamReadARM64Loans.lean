import Proofs.QuicStreamReadARM64Cursor

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

theorem readWordStable {s t : Memory} {a : Address}
    (bytes : ∀ i < 8, t.read8 (address a i) = s.read8 (address a i)) :
    t.read64 a = s.read64 a := by
  have b0 : t.read8 (a + 0#64) = s.read8 (a + 0#64) := bytes 0 (by decide)
  have b1 : t.read8 (a + 1#64) = s.read8 (a + 1#64) := bytes 1 (by decide)
  have b2 : t.read8 (a + 2#64) = s.read8 (a + 2#64) := bytes 2 (by decide)
  have b3 : t.read8 (a + 3#64) = s.read8 (a + 3#64) := bytes 3 (by decide)
  have b4 : t.read8 (a + 4#64) = s.read8 (a + 4#64) := bytes 4 (by decide)
  have b5 : t.read8 (a + 5#64) = s.read8 (a + 5#64) := bytes 5 (by decide)
  have b6 : t.read8 (a + 6#64) = s.read8 (a + 6#64) := bytes 6 (by decide)
  have b7 : t.read8 (a + 7#64) = s.read8 (a + 7#64) := bytes 7 (by decide)
  simp only [Memory.read64, b0, b1, b2, b3, b4, b5, b6, b7]

structure LoopLoans (p : Profile) (k : Public) (s : CPU) : Prop where
  read : ∀ r ∈ dataLoans p k, ∀ a w, (w = 8 ∨ w = 1) → Within r a w →
    s.mem.canRead a w = true
  write : ∀ a, (destinationRegion k).Contains a → s.mem.canWrite a 1 = true

theorem LoopLoans.readOnly {p : Profile} {k : Public} {s t : CPU}
    (loans : LoopLoans p k s) (readOnly : ReadOnly s t) : LoopLoans p k t := by
  have eq := readOnly.memory
  exact ⟨fun r hr a w hw bounded => eq ▸ loans.read r hr a w hw bounded,
    fun a ha => eq ▸ loans.write a ha⟩

theorem LoopLoans.afterCopy {p : Profile} {k : Public} {base resume : Address} {s t : CPU}
    {n : Nat} (loans : LoopLoans p k s) (result : CopyResult base resume s t n) :
    LoopLoans p k t := by
  refine ⟨fun r hr a w hw bounded => result.readable a w (loans.read r hr a w hw bounded), ?_⟩
  intro a ha
  rw [writePermUnchanged result.permiss]
  exact loans.write a ha

theorem arenaByte {p : Profile} {k : Public} (geometry : Geometry p k) {i : Nat}
    (bound : i < k.values.arenaExtent) :
    Within (arenaRegion k) (address k.arena i) 1 := by
  have loan : arenaRegion k ∈ readLoans p k := by simp [readLoans, dataLoans]
  exact address_within _ (geometry.validReads _ loan) _ _ (by decide) (by
    change i + 1 ≤ k.values.arenaExtent
    omega)

theorem arenaHeader {p : Profile} {k : Public} (geometry : Geometry p k) {link : Nat}
    (bound : headerFits k.values.arenaExtent link) :
    Within (arenaRegion k) (address k.arena link) 8 ∧
    Within (arenaRegion k) (address k.arena (link + 8)) 8 := by
  have loan : arenaRegion k ∈ readLoans p k := by simp [readLoans, dataLoans]
  have valid := geometry.validReads _ loan
  obtain ⟨_, _, bound⟩ := bound
  change link + 16 ≤ k.values.arenaExtent at bound
  exact ⟨address_within _ valid _ _ (by decide) (show link + 8 ≤ k.values.arenaExtent by omega),
    address_within _ valid _ _ (by decide) (show link + 8 + 8 ≤ k.values.arenaExtent by omega)⟩

theorem destinationIndexDistinct {p : Profile} {k : Public} (geometry : Geometry p k)
    (fits : destinationFits k.values) (i j : Nat) (hi : i < k.values.count)
    (hj : j < k.values.count)
    (eq : address (destination k).base i = address (destination k).base j) : i = j := by
  unfold destination at eq
  unfold destinationFits at fits
  rw [if_pos fits] at eq
  change address (address k.dst k.values.destinationStart) i =
    address (address k.dst k.values.destinationStart) j at eq
  rw [address_add, address_add] at eq
  have values := congrArg BitVec.toNat eq
  have valid := geometry.validDestination
  change k.dst.toNat + k.values.destinationExtent ≤ 2^64 at valid
  rw [address_toNat _ _ (by omega), address_toNat _ _ (by omega)] at values
  omega

end Quic.StreamRead.ARM64
