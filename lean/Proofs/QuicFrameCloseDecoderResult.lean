import Proofs.QuicFrameCloseDecoderAccess
import Proofs.QuicV3Baseline

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Lookup (atByte)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat} {m orig : Bytes}

def sourceRead (x : Bytes) (v : Address) := (x v.toNat).toBitVec

def widths (b : Buffers) (p : Profile) (x : Bytes) :=
  V3.selectors (b.args p) (sourceRead x) 3 b.first

def parse (b : Buffers) (orig : Bytes) :=
  V3.reference b.first (packetBytes b orig)

def Decoded (p : Profile) (b : Buffers) (orig mem : Bytes) (status : Option Address) : Prop :=
  match parse b orig with
  | .ok (vs,next) => vs.length = 3 ∧ next ≤ b.stop ∧ status = some 0 ∧
      V3.Published (b.args p) (wordAt mem) (vs ++ [BitVec.ofNat 64 next])
  | .error code => code = 2 ∧ status = some 2

theorem capacity (g : Geometry p b) :
    (BitVec.ofNat 64 (b.stop-b.first)).toNat = b.stop - b.first := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := g.cap
  omega

theorem wireLength (g : Geometry p b) (x : Bytes) :
    b.first + (packetBytes b x).length = b.stop := by
  simp only [packetBytes,Vget.wireBytes,List.length_map,List.length_range,capacity g]
  exact Nat.add_sub_of_le g.ordered

theorem wireSafe (g : Geometry p b) {i : Nat} (hi : i < b.stop) :
    untouched p b ((b.args p).byte i) := by
  have mem : b.wire.Contains ((b.args p).byte i) := by
    have h := inside_offset g.packetValid (d := i) (w := 1) hi (by decide)
    exact submem h (by change (Region.mk ((b.args p).byte i) 1).Contains _; simp [Region.Contains])
  exact ⟨g.inputs b.wire (by simp) _ (by simp) _ mem, fun hx =>
    g.inputs b.wire (by simp) (b.stack p) (by simp) _ mem (submem (Geometry.scratchStack p b) hx)⟩

theorem wireEq (g : Geometry p b) {f : Address → BitVec 8}
    (same : ∀ v, untouched p b v → f v = sourceRead orig v) :
    (b.args p).input f = packetBytes b orig := by
  unfold V3.Args.input packetBytes Vget.wireBytes
  apply List.map_congr_left
  intro i hi
  change i ∈ List.range (BitVec.ofNat 64 (b.stop-b.first)).toNat at hi
  rw [List.mem_range,capacity g] at hi
  change UInt8.ofBitVec (f (atByte (atByte b.packet b.first) i)) =
    UInt8.ofBitVec (sourceRead orig (atByte (atByte b.packet b.first) i))
  have eq : atByte (atByte b.packet b.first) i = (b.args p).byte (b.first+i) := by
    simp [atByte,V3.Args.byte,Buffers.args,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq,same _ (wireSafe g (by omega))]

theorem widthsEq (g : Geometry p b) {f : Address → BitVec 8}
    (same : ∀ v, untouched p b v → f v = sourceRead orig v) (k i : Nat) :
    V3.selectors (b.args p) f k i = V3.selectors (b.args p) (sourceRead orig) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [V3.selectors,V3.selectors]
    split
    · rename_i h
      dsimp only
      rw [same _ (wireSafe g h),ih]
    · rfl

theorem resultWord (g : Geometry p b) {j : Nat} (hj : j < 4) :
    Cell p b ((b.args p).slot j) :=
  (decoderSlot g (n := 8) ⟨rfl,j,hj,rfl⟩).2.1

theorem decoded {status : Option Address} {read : Address → Address}
    (same : ∀ j, j < 4 → read ((b.args p).slot j) = wordAt m ((b.args p).slot j))
    (ok : match parse b orig with
      | .ok (vs,next) => vs.length = 3 ∧ next ≤ b.stop ∧ status = some 0 ∧
          V3.Published (b.args p) read (vs ++ [BitVec.ofNat 64 next])
      | .error code => code = 2 ∧ status = some 2) : Decoded p b orig m status := by
  unfold Decoded
  cases h : parse b orig with
  | error code => simpa [h] using ok
  | ok val =>
    obtain ⟨vs,next⟩ := val
    rw [h] at ok
    obtain ⟨length,high,hstatus,pub⟩ := ok
    refine ⟨length,high,hstatus,?_⟩
    intro j hj
    rw [← same j (by simpa [length] using hj)]
    exact pub _ hj

def Change (b : Buffers) (p : Profile) (m n : Bytes) :=
  ∀ v : Address, ¬ (b.args p).result.Contains v → n v.toNat = m v.toNat

theorem Change.view {new : Bytes} (diff : Change b p m new) (g : Geometry p b)
    (h : View b m orig) : View b new orig := by
  intro v hv
  refine (diff v ?_).trans (h _ hv)
  intro hit
  have stack := submem (outputStack g) hit
  exact hv.elim (fun ok => g.eventApart (by simp) _ ok stack)
    (fun ok => g.stateApart (by simp) _ ok stack)

theorem Change.saved {new : Bytes} (diff : Change b p m new) (g : Geometry p b)
    (cell : Cell p b v)
    (away : v.toNat+8 ≤ (b.output p).toNat ∨ (b.output p).toNat+32 ≤ v.toNat) :
    wordAt new v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos := offset_nat (subvalid g.scratch cell.write) (d := i) (w := 1) hi (by decide)
  simp only at pos
  rw [← pos]
  apply diff
  change ¬ (Region.mk (b.output p) 32).Contains _
  simp only [Region.Contains,pos]
  omega

end Quic.FrameClose.Registered
