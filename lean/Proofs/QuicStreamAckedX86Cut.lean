import Proofs.QuicStreamAckedX86Bump
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def cut (a : Invocation os) (m : Mem) := m.writeSize .b (streamPtr a + 200) 5

theorem cut_spec (e : Loaded l a) (m : Mem) :
    MemoryFrame (buffers a).ram.Contains m (cut a m) ∧
      stateBytes (bytes (cut a m)) (buffers a) =
        truncate (stateBytes (bytes m) (buffers a)) (input a).stream := by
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
    have ne : q ≠ v := fun eq => away (eq.symm ▸ area)
    change (m.write v 5).read q = _
    exact Mem.read_write_ne _ _ _ _ ne
  · have eq : bytes (cut a m) = (Write.mk v.toNat 1 5).apply (bytes m) := by
      funext q
      by_cases fit : q < 2^64
      · let a' := BitVec.ofNat 64 q
        have nat : a'.toNat = q := by simp [a',Nat.mod_eq_of_lt fit]
        rw [← nat,bytes_address]
        simp only [Write.apply]
        split
        next hit =>
          have same : a' = v := BitVec.eq_of_toNat_eq (by omega)
          rw [same,Nat.sub_self]
          change UInt8.ofBitVec ((m.write v 5).read v) = 5
          rw [Mem.read_write_same]; rfl
        next miss =>
          have ne : a' ≠ v := by intro eq; rw [eq] at miss;omega
          rw [bytes_address]
          change UInt8.ofBitVec ((m.write v 5).read a') = _
          rw [Mem.read_write_ne _ _ _ _ ne]
      · have hi := v.isLt
        simp only [Write.apply,if_neg (by omega : ¬ (v.toNat ≤ q ∧ q < v.toNat+1))]
        unfold bytes Quic.HeapFree.X86_64.bytes
        rw [if_neg fit,if_neg fit]
    rw [eq,loc]
    let buf : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
    exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) buf [⟨d,1,5⟩]

end Quic.StreamAcked.X86_64
