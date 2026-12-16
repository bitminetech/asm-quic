import Proofs.QuicStreamAdvanceDrain
import Proofs.QuicHandshakeCompleteARM64Evaluation
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def arena (a : Invocation os) (s : State) := stateBytes (bytes s.mem) (buffers a)

theorem code_size (os : OS) (p : Buffers) : (p.code os.profile).size = 128 := by
  cases os <;> rfl

theorem own_size (os : OS) : ownSize os.profile = 112 := by
  cases os <;> rfl

theorem frame_base (os : OS) (p : Buffers) : p.frameBase os.profile = p.sp - 112 := by
  cases os <;> rfl

theorem stack_room (g : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 112) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (p.sp - 112 + BitVec.ofNat 64 off) w := by
  rw [← frame_base os]
  exact g.in_frame (by rw [own_size]; exact fit) pos

theorem image_preserved {m t : Memory} (g : Geometry os.profile p)
    (loaded : HasImage p.entry m)
    (h : MemoryFrame (p.stackWrite os.profile).Contains m t) :
    HasImage p.entry t := by
  apply keep_image h loaded
  intro i lt hw
  have read : (p.stackRead os.profile).Contains (p.entry + BitVec.ofNat 64 i) := by
    exact ⟨hw.1,Nat.lt_of_lt_of_le hw.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  apply g.codeApart _ (by simp : p.stackRead os.profile ∈ _) _ read
  apply address_inside p.entry g.codeValid
  change i < (p.code os.profile).size
  rw [code_size]
  exact lt

theorem stack_word (g : Geometry os.profile p) (off : Nat) (fit : off + 8 ≤ 112)
    (m : Memory) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m
      (m.write64 (p.sp - 112 + BitVec.ofNat 64 off) v) := by
  apply MemoryFrame.word
  have valid : (p.stackWrite os.profile).Valid := by
    have h := g.stackValid
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h
  exact fun _ hi => offset_in valid (stack_room g off 8 fit (by decide)) hi

theorem input_read {m t : Memory} (g : Geometry os.profile p)
    (h : MemoryFrame (p.stackWrite os.profile).Contains m t)
    (off : Nat) (fit : off + 8 ≤ 8) :
    t.read64 (p.request + BitVec.ofNat 64 off) =
      RangesAdd.readWord (bytes m) (p.request.toNat + off) := by
  have nat := offset_nat g.inputValid fit (by decide : 0 < 8)
  change (p.request + BitVec.ofNat 64 off).toNat = p.request.toNat + off at nat
  rw [h.read64]
  · apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat, ← Quic.HeapAlloc.ARM64.le64 _ _ (by
      rw [nat]
      have valid : p.request.toNat + 8 ≤ 2^64 := g.inputValid
      omega), nat]
    rfl
  · intro i hi wr
    apply g.inputApart _ (offset_in g.inputValid (inside_offset g.inputValid fit (by decide : 0 < 8)) hi)
    exact ⟨wr.1,Nat.lt_of_lt_of_le wr.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

end Quic.HandshakeComplete.Machine.ARM64
