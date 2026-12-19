import Proofs.QuicFrameStreamScope
import Proofs.QuicFrameStreamARM64Finish

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 112) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

open Quic.HeapAlloc.Registered (inside_offset)

theorem advanceLogScope (e : Loaded load a) :
    Scoped os.profile a.b (advanceLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogScope (e : Loaded load a) :
    Scoped os.profile a.b (nonemptyLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogScope (e : Loaded load a) :
    Scoped os.profile a.b (moreTestLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem choiceLogScope (e : Loaded load a) (q : Request) :
    Scoped os.profile a.b (choiceLog a.b q) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countLogScope (e : Loaded load a) :
    Scoped os.profile a.b (countLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 88 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem fillLogScope (e : Loaded load a) :
    Scoped os.profile a.b (fillLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 96 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem failLogScope (e : Loaded load a) :
    Scoped os.profile a.b (failLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) :
    Scoped os.profile a.b (gateLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem marshalLogScope (e : Loaded load a) :
    Scoped os.profile a.b (marshalLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogScope (e : Loaded load a) :
    Scoped os.profile a.b (measureLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 88 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadLogScope (e : Loaded load a) :
    Scoped os.profile a.b (leadLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogScope (e : Loaded load a) :
    Scoped os.profile a.b (appendLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) :
    Scoped os.profile a.b (publishLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem leadReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped os.profile a.b (leadReadLog a.b i) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem tailReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped os.profile a.b (tailReadLog a.b i) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 48 16 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 32 16 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 16 16 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 0 16 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomLogScope (e : Loaded load a) :
    Scoped os.profile a.b (roomLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem splitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (splitLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem saveLogScope (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Scoped os.profile a.b (saveLog os a.b n) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogScope (e : Loaded load a) :
    Scoped os.profile a.b (unpackLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 16) e.geometry.event (by change 0+16 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 16) e.geometry.event (by change 16+16 ≤ 32; decide) (by decide))))) ?_
  exact Scoped.empty

theorem widthLogScope (e : Loaded load a) :
    Scoped os.profile a.b (widthLog a.b) := by
  have len : (a.b.code os.profile).size = 260 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameStream.ARM64
