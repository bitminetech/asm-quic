import Proofs.QuicFrameStreamScope
import Proofs.QuicFrameStreamRISCV64Finish

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 128) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq]
  exact e.geometry.frameWord bound pos

open Quic.HeapAlloc.Registered (inside_offset)

theorem advanceLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (advanceLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 130) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (beginLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (nonemptyLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (moreTestLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem choicePrefixScope (e : Loaded load a) :
    Scoped .linuxRV a.b (choicePrefix a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem choiceTailScope (e : Loaded load a) :
    Scoped .linuxRV a.b (choiceTail a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (countLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 104 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem fillLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (fillLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 112 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 120 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem failLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (failLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (gateLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 50) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issueLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem marshalLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (marshalLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (measureLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 104 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (leadLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (appendLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (publishLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 194) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 40 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 56 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 72 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem leadReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped .linuxRV a.b (leadReadLog a.b i) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem tailReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped .linuxRV a.b (tailReadLog a.b i) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 0 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 8 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 16 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 24 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 32 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 40 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 48 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 56 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 214) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 64 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 72 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (roomLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem splitLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (splitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem saveLogScope (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Scoped .linuxRV a.b (saveLog a.b n) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 122) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (unpackLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 8) e.geometry.event (by change 0+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 8) (w := 8) e.geometry.event (by change 8+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 24) (w := 8) e.geometry.event (by change 24+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 8) e.geometry.event (by change 16+8 ≤ 32; decide) (by decide))))) ?_
  exact Scoped.empty

theorem widthLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (widthLog a.b) := by
  have len : (a.b.code .linuxRV).size = 224 := rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameStream.RISCV64
