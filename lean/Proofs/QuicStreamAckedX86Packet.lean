import Proofs.QuicStreamAckedX86Args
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

theorem arg_eq (p : Buffers) (os : OS) : p.arg os.profile = frame p := by
  cases os <;> exact BitVec.add_zero _

theorem packet_read (g : Geometry os.profile p) (m : Mem) (d : Nat) (fit : d+8 ≤ 72) :
    readWord (bytes m) (slot p d).toNat = m.readSize .q (slot p d) := by
  apply BitVec.eq_of_toNat_eq
  have room : inside (p.stackRead os.profile) (slot p d) 8 :=
    g.stack_read (stack_room g d 8 fit (by decide))
  have bound : (slot p d).toNat + 8 ≤ 2^64 := Nat.le_trans room.2 g.stackValid
  rw [StreamAdvance.wordNat, ← Quic.HeapFree.X86_64.le64 _ _ bound]

theorem packet_offset (g : Geometry os.profile p) {d : Nat} (fit : d+8 ≤ 32) :
    (p.arg os.profile).toNat + d = (slot p (0+d)).toNat := by
  have f : (frame p).toNat + 72 ≤ 2^64 := by
    have valid := g.frame_valid
    change (p.frameBase os.profile).toNat + ownSize os.profile ≤ 2^64 at valid
    rw [frame_base,own_size] at valid; exact valid
  rw [arg_eq]
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Packed.words (g : Geometry os.profile p) {m : Mem} {r : Interval} {c : Address}
    (h : Packed p m r c) :
    let b := (p.arg os.profile).toNat
    readWord (bytes m) b = r.start ∧ readWord (bytes m) (b+8) = r.stop ∧ readWord (bytes m) (b+16) = c := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq := packet_offset g (d := 0) (by decide)
    rw [Nat.add_zero] at eq
    rw [eq,packet_read g _ _ (by decide)]; exact h.start
  · rw [packet_offset g (by decide),packet_read g _ _ (by decide)]; exact h.stop
  · rw [packet_offset g (by decide),packet_read g _ _ (by decide)]; exact h.last

theorem Packed.request (g : Geometry os.profile p) {m : Mem} {r : Interval}
    (h : Packed p m r 6) :
    RangesAdd.requestAt (bytes m) (p.arg os.profile).toNat = ⟨r,6⟩ := by
  obtain ⟨eq1,eq2,eq3⟩ := h.words g
  rw [RangesAdd.requestAt,eq1,eq2,eq3]
  rfl

theorem Saved.word (g : Geometry os.profile p) {m : Mem} {v : Address}
    (h : Saved p s v m) :
    readWord (bytes m) (p.offsetPtr os.profile).toNat = v := by
  have eq : (p.offsetPtr os.profile) = slot p 24 := by
    unfold Buffers.offsetPtr
    rw [arg_eq]
    rfl
  rw [eq,packet_read g _ _ (by decide)]
  exact h.offset

end Quic.StreamAcked.X86_64
