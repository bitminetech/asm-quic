import Proofs.QuicFrameStreamScope
import Proofs.QuicFrameStreamX86Finish

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 120) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushed (e : Loaded load a) (d : Nat) (fit : 8 ≤ d) (hi : d ≤ 120) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (120-d) := by
    unfold frameBase
    have eq : BitVec.ofNat 64 d + BitVec.ofNat 64 (120-d) = 120 := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show d ≤ 120 by omega)]; rfl
    rw [← eq]; bv_omega
  rw [addr]
  exact localCell e _ _ (by omega) (by decide)

open Quic.HeapAlloc.Registered (inside_offset)

theorem advanceLogScope (e : Loaded load a) :
    Scoped os.profile a.b (advanceLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 147) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 151) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 39) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 47) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogScope (e : Loaded load a) :
    Scoped os.profile a.b (nonemptyLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 61) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogScope (e : Loaded load a) :
    Scoped os.profile a.b (moreTestLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 115) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem choiceLogScope (e : Loaded load a) (q : Request) :
    Scoped os.profile a.b (choiceLog a.b q) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countLogScope (e : Loaded load a) :
    Scoped os.profile a.b (countLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 56 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem fillLogScope (e : Loaded load a) :
    Scoped os.profile a.b (fillLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 201) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 72 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem failLogScope (e : Loaded load a) :
    Scoped os.profile a.b (failLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 242) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) :
    Scoped os.profile a.b (gateLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 53) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 59) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 226) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem marshalLogScope (e : Loaded load a) :
    Scoped os.profile a.b (marshalLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 213) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 218) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 223) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogScope (e : Loaded load a) :
    Scoped os.profile a.b (measureLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 153) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (localCell e 56 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 161) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadLogScope (e : Loaded load a) :
    Scoped os.profile a.b (leadLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 105) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogScope (e : Loaded load a) :
    Scoped os.profile a.b (appendLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 129) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 135) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) :
    Scoped os.profile a.b (publishLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 231) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (by simpa using localCell e 0 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 235) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 32 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem leadReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped os.profile a.b (leadReadLog a.b i) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem tailReadLogScope (e : Loaded load a) {i : Nat} (hi : i < a.b.capacity) :
    Scoped os.profile a.b (tailReadLog a.b i) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide)))))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 247) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 251) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (pushed e 32 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 253) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (pushed e 24 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 255) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (pushed e 16 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (Geometry.inStack (pushed e 8 (by decide) (by decide))))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 257) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (.inl (return_slot e))))))) ?_
  exact Scoped.empty

theorem roomLogScope (e : Loaded load a) :
    Scoped os.profile a.b (roomLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 99) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem splitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (splitLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 179) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (by simpa using localCell e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 189) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem saveLogScope (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Scoped os.profile a.b (saveLog os a.b n) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 137) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogScope (e : Loaded load a) :
    Scoped os.profile a.b (unpackLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 13) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 19) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 8) e.geometry.event (by change 0+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 8) (w := 8) e.geometry.event (by change 8+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 24) (w := 8) e.geometry.event (by change 24+8 ≤ 32; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 8) e.geometry.event (by change 16+8 ≤ 32; decide) (by decide))))) ?_
  exact Scoped.empty

theorem widthLogScope (e : Loaded load a) :
    Scoped os.profile a.b (widthLog a.b) := by
  have len : (a.b.code os.profile).size = 258 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 75) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 81) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 87) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 93) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameStream.X86_64
