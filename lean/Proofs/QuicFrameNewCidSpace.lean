import Expected.QuicFrameNewCidLayout
import Proofs.QuicStreamFreeNested

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem safe {r : Region} (hr : r ∈ [b.input, b.source, b.code p]) {v : Address}
    (live : r.Contains v) : untouched p b v := by
  have sep : r ∈ [b.input,b.source,b.stack p,b.code p] := by
    simp at hr ⊢
    rcases hr with h | h | h <;> simp [h]
  have arenaSep : r ∈ [b.input,b.source,b.answer,b.stack p,b.code p] := by
    simp at hr ⊢
    rcases hr with h | h | h <;> simp [h]
  exact ⟨fun hit => g.stateSep _ arenaSep v hit live,
    fun hit => g.outputSep _ sep v hit live,
    fun hit => g.stackSep _ hr v (submem (scratchStack p b) hit) live⟩

theorem codeProtected {v} (live : Executable p b v) : untouched p b v :=
  g.safe (r := b.code p) (by simp) live

theorem eventProtected {v} (live : b.input.Contains v) : untouched p b v :=
  g.safe (r := b.input) (by simp) live

theorem packetProtected {v} (live : b.source.Contains v) : untouched p b v :=
  g.safe (r := b.source) (by simp) live

theorem stack_nat : (b.stackBase p).toNat = b.sp.toNat - writable p := by
  have := g.below
  have := BitVec.isLt b.sp
  unfold Buffers.stackBase
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Geometry
end Quic.FrameNewCid.Registered
