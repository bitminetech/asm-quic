import Proofs.QuicStreamCreditRISCV64Loads

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false

def patch (s : Guest) (m : RAMMachine) (p v : Baseline.Address) : RAMMachine :=
  patchWord m (s.physicalAt p) v

theorem patch_mem {s : Guest} {m n : RAMMachine} (h : m.mem = n.mem) (p v : Baseline.Address) :
    (patch s m p v).mem = (patch s n p v).mem := by
  unfold patch patchWord
  generalize List.range 8 = indices
  induction indices generalizing m n with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, h]

theorem patch_outside {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (p v a : Baseline.Address) (which : p ∈ writeAddresses s.buffers)
    (out : ¬ (Region.mk p 8).Contains a) :
    (patch s m p v).mem[(s.physicalAt a).toNat]? = m.mem[(s.physicalAt a).toNat]? := by
  apply patchWord_outside
  intro j hj eq
  exact e.writableNoSynonym p which a out j hj (BitVec.eq_of_toNat_eq eq)

theorem patch_keeps_word {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} {p a : Baseline.Address} (v : Word) (which : p ∈ writeAddresses s.buffers)
    (outside : ∀ j < 8, ¬ (Region.mk p 8).Contains (address a j))
    (unchanged : WordUnchanged s m a) : WordUnchanged s (patch s m p v) a := by
  intro j hj
  exact (patch_outside e _ _ _ _ which (outside j hj)).trans (unchanged j hj)

def Side.region (d : Side) (b : Buffers) : Region :=
  match d with
  | .stream => b.streamRegion
  | .connection => b.connectionRegion

theorem Side.base_region (d : Side) (b : Buffers) : (d.region b).base = d.slot b := by
  cases d <;> rfl

theorem Side.valid (d : Side) {p : Public} (g : Geometry .linuxRV p) : (d.region p.buffers).Valid := by
  cases d <;> first | exact g.streamValid | exact g.connectionValid

theorem region_word_valid {r : Region} {i : Nat} (h : r.Valid) (fits : i + 8 ≤ r.size) :
    (Region.mk (address r.base i) 8).Valid := by
  change (address r.base i).toNat + 8 ≤ 2^64
  rw [offset_toNat r h (by omega)]
  unfold Region.Valid at h
  omega

theorem region_word_mem {r : Region} {i : Nat} (h : r.Valid) (fits : i + 8 ≤ r.size)
    {a : Baseline.Address} (inside : (Region.mk (address r.base i) 8).Contains a) :
    r.Contains a := by
  have lo := inside.1
  have hi := inside.2
  change (address r.base i).toNat ≤ a.toNat at lo
  change a.toNat < (address r.base i).toNat + 8 at hi
  rw [offset_toNat r h (by omega)] at lo hi
  constructor <;> omega

theorem word_apart {r q : Region} {i j : Nat} (vr : r.Valid) (vq : q.Valid)
    (sep : r.Disjoint q) (hr : i + 8 ≤ r.size) (hq : j + 8 ≤ q.size) :
    ∀ k < 8, ¬ (Region.mk (address q.base j) 8).Contains (address (address r.base i) k) := by
  intro k hk h
  apply sep _ _ (region_word_mem vq hq h)
  exact region_word_mem vr hr (offset_mem _ (region_word_valid vr hr) hk)

theorem same_word_apart {r : Region} {i j : Nat} (vr : r.Valid)
    (hi : i + 8 ≤ r.size) (hj : j + 8 ≤ r.size) (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    ∀ k < 8, ¬ (Region.mk (address r.base j) 8).Contains (address (address r.base i) k) := by
  intro k hk h
  have lo := h.1
  have up := h.2
  change (address r.base j).toNat ≤ (address (address r.base i) k).toNat at lo
  change (address (address r.base i) k).toNat < (address r.base j).toNat + 8 at up
  change (address r.base i + BitVec.ofNat 64 k).toNat < _ at up
  change _ ≤ (address r.base i + BitVec.ofNat 64 k).toNat at lo
  rw [address_add, offset_toNat r vr (show i+k < r.size by omega),
    offset_toNat r vr (show j < r.size by omega)] at lo up
  omega

theorem stream_connection {p : Public} (g : Geometry .linuxRV p) :
    p.buffers.streamRegion.Disjoint p.buffers.connectionRegion :=
  (List.pairwise_cons.mp g.separate).1 _ (by simp)

theorem connection_stream {p : Public} (g : Geometry .linuxRV p) :
    p.buffers.connectionRegion.Disjoint p.buffers.streamRegion :=
  fun a h1 h2 => stream_connection g a h2 h1

theorem config_stream {p : Public} (g : Geometry .linuxRV p) :
    p.buffers.configRegion.Disjoint p.buffers.streamRegion := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.configRegion (by simp)
  exact fun a c s => h a s c

theorem maxWordValid {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    (Region.mk (d.maxAddress p.buffers) 8).Valid := by
  unfold Side.maxAddress
  rw [← d.base_region]
  exact region_word_valid (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

theorem flagWordValid {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    (Region.mk (d.flagAddress p.buffers) 8).Valid := by
  unfold Side.flagAddress
  rw [← d.base_region]
  exact region_word_valid (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

theorem flagApartMax {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    ∀ j < 8, ¬ (Region.mk (d.maxAddress p.buffers) 8).Contains (address (d.flagAddress p.buffers) j) := by
  unfold Side.maxAddress Side.flagAddress
  rw [← d.base_region]
  exact same_word_apart (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

theorem maxApartFlag {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    ∀ j < 8, ¬ (Region.mk (d.flagAddress p.buffers) 8).Contains (address (d.maxAddress p.buffers) j) := by
  unfold Side.maxAddress Side.flagAddress
  rw [← d.base_region]
  exact same_word_apart (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

theorem doneApartMax {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    ∀ j < 8, ¬ (Region.mk (d.maxAddress p.buffers) 8).Contains (address (d.doneAddress p.buffers) j) := by
  unfold Side.maxAddress Side.doneAddress
  rw [← d.base_region]
  exact same_word_apart (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

theorem doneApartFlag {p : Public} (g : Geometry .linuxRV p) (d : Side) :
    ∀ j < 8, ¬ (Region.mk (d.flagAddress p.buffers) 8).Contains (address (d.doneAddress p.buffers) j) := by
  unfold Side.flagAddress Side.doneAddress
  rw [← d.base_region]
  exact same_word_apart (d.valid g) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize]) (by cases d <;> simp [Side.region, Side.maxOffset, Side.flagOffset, Side.doneOffset, Buffers.streamRegion, Buffers.connectionRegion, streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize, connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize])

end Quic.StreamCredit.RISCV64
