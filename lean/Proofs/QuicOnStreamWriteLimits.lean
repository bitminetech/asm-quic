import Proofs.QuicOnStreamWriteSelection

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes}

abbrev spanFull (x : Input) :=
  (0x3fffffffffffffff#64 - BitVec.ofNat 64 x.written).toNat < (BitVec.ofNat 64 x.count).toNat
abbrev queueFull (x : Input) :=
  (BitVec.ofNat 64 x.limit).toNat <
    (BitVec.ofNat 64 x.written - BitVec.ofNat 64 x.base + BitVec.ofNat 64 x.count).toNat



theorem Agrees.fits (h : Agrees b m x) (nz : x.offset ≠ 0) :
    x.Fits ↔ ¬ spanFull x ∧ ¬ queueFull x := by
  obtain ⟨heap,owner⟩ := h.valid.owner nz
  obtain ⟨span,q⟩ := guard heap owner h.eventBound h.valid
  have eq : ¬ spanFull x ↔ x.written + x.count < StreamRead.streamLimit := by
    rw [← span, BitVec.le_def,spanFull]
    omega
  rw [eq,Input.Fits]
  apply and_congr_right
  intro ok
  have limit : (BitVec.ofNat 64 x.limit).toNat = x.limit := by
    rw [Input.limit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)]
  rw [queueFull,limit,(q ok).1]
  omega

theorem Agrees.limit (h : Agrees b m x) (g : Geometry p b) :
    inside b.arena (b.state + 144) 8 ∧ (b.state + 144).toNat % 8 = 0 ∧
    wordAt m (b.state + 144) = BitVec.ofNat 64 x.limit := by
  have sz : 144+8 ≤ b.extent := Nat.le_trans (by decide) h.lower
  have pos : (b.state + 144).toNat = b.state.toNat + 144 := offset_nat g.state sz (by decide)
  have := g.stateAlign
  exact ⟨inside_offset g.state sz (by decide),by omega,
    congrArg (BitVec.ofNat 64) (h.stateRead g sz (by decide))⟩

theorem Agrees.written (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0) :
    inside b.arena (streamPtr b x + 96) 8 ∧ (streamPtr b x + 96).toNat % 8 = 0 ∧
    wordAt m (streamPtr b x + 96) = BitVec.ofNat 64 x.written :=
  h.field g nz 96 (by decide) (by decide)

theorem Agrees.base (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0) :
    inside b.arena (streamPtr b x + 88) 8 ∧ (streamPtr b x + 88).toNat % 8 = 0 ∧
    wordAt m (streamPtr b x + 88) = BitVec.ofNat 64 x.base :=
  h.field g nz 88 (by decide) (by decide)

end Quic.OnStreamWrite.Registered
