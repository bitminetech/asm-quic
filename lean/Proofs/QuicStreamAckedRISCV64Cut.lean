import Proofs.QuicStreamAckedRISCV64Bump
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def cut (a : Invocation) (m : Bytes) := (Write.mk (streamPtr a + 200).toNat 1 5).apply m

theorem cut_spec (e : Loaded l a) (m : Bytes) :
    MemoryFrame (buffers a).ram.Contains m (cut a m) ∧
      stateBytes (cut a m) (buffers a) =
        truncate (stateBytes m (buffers a)) (input a).stream := by
  let d := (input a).stream + 200
  let v := streamPtr a + 200
  let p := buffers a
  have pos : inside p.ram v 1 := stream_scope e 200 1 (by decide) (by decide)
  have area : p.ram.Contains v := ⟨pos.1,pos.2⟩
  have loc : v.toNat = p.state.toNat + d := by
    have eq : v = ptr p d := streamAddr a 200
    rw [eq]
    exact offset_nat e.geometry.stateValid (d := d)
      (by change (input a).stream+200+1 ≤ (buffers a).extent;have := slot_fit a;omega)
      (by decide : 0 < 1)
  constructor
  · intro q away
    have ne : q.toNat ≠ v.toNat := fun eq => away ((BitVec.eq_of_toNat_eq eq).symm ▸ area)
    change (Write.mk v.toNat 1 5).apply m q.toNat = _
    simp only [Write.apply,if_neg (by omega : ¬ (v.toNat ≤ q.toNat ∧ q.toNat < v.toNat+1))]
  · have eq : cut a m = (Write.mk v.toNat 1 5).apply m := by
      rfl
    rw [eq,loc]
    let buf : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
    exact Quic.HeapAlloc.Registered.relocate_writes m buf [⟨d,1,5⟩]

theorem can_cut (e : Loaded l a) :
    canWrite (buffers a) (streamPtr a + 200) 1 :=
  ⟨Or.inl rfl,Nat.mod_one _,Or.inl (stream_scope e 200 1 (by decide) (by decide))⟩

theorem cutBytes (e : Loaded l a) (s : RAMMachine) :
    bytes a (storeStep l.actualEntry 132 s (a.physical (streamPtr a + 200)) 1 5) =
      cut a (bytes a s) := by
  let v := streamPtr a + 200
  have stageMem : bytes a (stage l.actualEntry 132 s) = bytes a s := rfl
  funext q
  have fit : v.toNat+1 ≤ 2^64 := v.isLt
  have eq := patch_data_bytes e (stage l.actualEntry 132 s) v.toNat 1 (by decide) 5 fit
    (by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; exact can_cut e) q
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,stageMem] at eq
  change bytes a (patch (stage l.actualEntry 132 s) (a.physical v) 1 5) q =
    (Write.mk v.toNat 1 5).apply (bytes a s) q
  rw [eq]
  simp only [Write.apply]
  split
  next hit => rw [show q-v.toNat = 0 by omega]; rfl
  next => rfl

end Quic.StreamAcked.RISCV64
