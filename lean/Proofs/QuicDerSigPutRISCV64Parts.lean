import Proofs.QuicDerSigPutRISCV64Middle

set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntPut (address address_add address_nat contains_address contains_subregion region slice slice_ext)
open Quic.DerIntPut.RISCV64 (Guest liveByte)
open Quic.Put24.Contract (Load)

def PairBytes (g : Guest) (p : Public) (t : RAMMachine) : Prop :=
  slice (liveByte g t) (address p.dst 2) p.r.bytes =
      Quic.DerIntPut.reference (slice (liveByte g g.machine) p.src 32) ∧
  slice (liveByte g t) (address p.dst (2 + p.r.bytes)) p.s.bytes =
      Quic.DerIntPut.reference (slice (liveByte g g.machine) (address p.src 32) 32) ∧
  ByteFrame g (fun a => (region (address p.dst 2) (p.r.bytes + p.s.bytes)).Contains a ∨
    (p.stackWritable .linuxRV).Contains a) g.machine t

theorem pairBytes {l a b : Load .linuxRV} {g t z : Guest} {u v : RAMMachine}
    (entry : Loaded l g) (first : Called l a g u t false) (second : Called l b g v z true)
    (startStack : ByteFrame g ((key l g).stackWritable .linuxRV).Contains g.machine u)
    (mid : v.mem = t.machine.mem) :
    PairBytes g (key l g) z.machine := by
  let p := key l g
  let q := integerKey .linuxRV p false 18
  let r := integerKey .linuxRV p true 38
  obtain ⟨_, validR, capR⟩ := scalar_size (Quic.DerIntPut.length_slice (liveByte g g.machine) p.src 32)
  obtain ⟨_, validS, capS⟩ := scalar_size (Quic.DerIntPut.length_slice (liveByte g g.machine) (address p.src 32) 32)
  change 3 ≤ p.r.bytes at validR
  change p.r.bytes ≤ 35 at capR
  change 3 ≤ p.s.bytes at validS
  change p.s.bytes ≤ 35 at capS
  have outR := first.encodedBytes
  change slice (liveByte g t.machine) (address p.dst 2) p.r.bytes =
    Quic.DerIntPut.reference (slice (liveByte g g.machine) (address p.src 0) 32) at outR
  rw [Quic.DerIntPut.address_zero] at outR
  have untouchedR (addr) (hR : ¬ (region (address p.dst 2) p.r.bytes).Contains addr)
      (hCount : ¬ (region q.written 8).Contains addr) := first.memory addr (fun h => h.elim hR hCount)
  have untouchedS (addr) (hS : ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr)
      (hCount : ¬ (region r.written 8).Contains addr) := second.memory addr (fun h => h.elim hS hCount)
  have middleSame (addr) : liveByte g v addr = liveByte g t.machine addr := by
    unfold liveByte
    rw [mid]
  have destValid := entry.geometry.valuesValid.2.1
  have bodyValid : (region (address p.dst 2) (p.r.bytes + p.s.bytes)).Valid :=
    regionSub destValid (by decide) (by omega)
  have bodyRight : address (address p.dst 2) p.r.bytes = address p.dst (2+p.r.bytes) := address_add _ _ _
  have rightOutside (i : Nat) (hi : i < p.r.bytes) :
      ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains (address (address p.dst 2) i) := by
    rw [← bodyRight]
    intro h
    have rnat := address_nat bodyValid (show p.r.bytes < p.r.bytes + p.s.bytes by omega)
    have inat := address_nat bodyValid (show i < p.r.bytes + p.s.bytes by omega)
    change (address (address p.dst 2) p.r.bytes).toNat ≤ (address (address p.dst 2) i).toNat ∧ _ at h
    rw [rnat, inat] at h
    omega
  have countOutside (i : Nat) (hi : i < p.r.bytes) :
      ¬ (region r.written 8).Contains (address (address p.dst 2) i) := by
    obtain ⟨_, inc⟩ := integerCountFits entry.geometry true 38
    have inDst : p.destination.Contains (address (address p.dst 2) i) := contains_subregion destValid
      (show 2 < 72 by decide) (show 2 + (p.r.bytes + p.s.bytes) ≤ 72 by omega)
      (contains_address bodyValid (show i < p.r.bytes + p.s.bytes by omega))
    exact fun h => entry.geometry.outputDisjoint.2.1 _ inDst (stackWritableInside (inc _ h))
  refine ⟨?_, second.encodedBytes, ?_⟩
  · rw [← outR]
    apply slice_ext
    intro i hi
    exact (untouchedS _ (rightOutside i hi) (countOutside i hi)).trans (middleSame _)
  · intro addr excluded
    have notStack : ¬ (p.stackWritable .linuxRV).Contains addr := fun h => excluded (.inr h)
    have notBody : ¬ (region (address p.dst 2) (p.r.bytes+p.s.bytes)).Contains addr :=
      fun h => excluded (.inl h)
    obtain ⟨_, countR⟩ := integerCountFits entry.geometry false 18
    obtain ⟨_, countS⟩ := integerCountFits entry.geometry true 38
    have noR : ¬ (region (address p.dst 2) p.r.bytes).Contains addr :=
      fun h => notBody (Quic.DerIntPut.contains_mono (by omega) h)
    have noS : ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr := by
      rw [← bodyRight]
      exact fun h => notBody (contains_subregion bodyValid (show p.r.bytes < p.r.bytes + p.s.bytes by omega) (by omega) h)
    exact (untouchedS _ noS (fun h => notStack (countS _ h))).trans ((middleSame _).trans
      ((untouchedR _ noR (fun h => notStack (countR _ h))).trans (startStack _ notStack)))

end Quic.DerSigPut.RISCV64
