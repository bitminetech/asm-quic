import Proofs.QuicPeerStreamRISCV64LastSlot
import Proofs.QuicPeerStreamScope

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 144) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq]
  exact e.geometry.frameWord bound pos

theorem stateRead (e : Loaded load a) (d : Nat) (fit : d ≤ 2184) (align : d % 8 = 0) :
    inside a.b.arena (connPtr a.input + BitVec.ofNat 64 d) 8 :=
  (View.paramField (mem := original a) (fun _ _ => rfl) e.geometry a.input fit align).insideState

theorem tableRead (e : Loaded load a) : inside a.b.arena (a.b.state + 928) 8 := by
  have lo := a.input.input.bounds.root_fit
  have hi := a.input.input.bounds.extent
  unfold Quic.HeapAlloc.fixedBytes at lo hi
  exact inside_offset e.geometry.state (d := 928) (by change 928 + 8 ≤ a.b.extent; omega) (by decide)

theorem argsLogScope (e : Loaded load a) : Scoped .linuxRV a.b (argsLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bumpLogScope (e : Loaded load a) : Scoped .linuxRV a.b (bumpLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem statusLogScope (e : Loaded load a) : Scoped .linuxRV a.b (statusLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedLogScope (e : Loaded load a) : Scoped .linuxRV a.b (exhaustedLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped .linuxRV a.b (connectLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (e.geometry.locals.1))))) ?_
  exact Scoped.empty

theorem maskLogScope (e : Loaded load a) : Scoped .linuxRV a.b (maskLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem numberLogScope (e : Loaded load a) : Scoped .linuxRV a.b (numberLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) : Scoped .linuxRV a.b (publishLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 194) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) : Scoped .linuxRV a.b (gateLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem invokeLogScope (e : Loaded load a) : Scoped .linuxRV a.b (invokeLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) : Scoped .linuxRV a.b (issueLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lastSlotLogScope (e : Loaded load a) : Scoped .linuxRV a.b (lastSlotLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2184 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (tableRead e))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem localCheckLogScope (e : Loaded load a) : Scoped .linuxRV a.b (localCheckLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2152 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitCheckLogScope (e : Loaded load a) : Scoped .linuxRV a.b (limitCheckLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2168 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem openCheckLogScope (e : Loaded load a) : Scoped .linuxRV a.b (openCheckLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped .linuxRV a.b (pushLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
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
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 88 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 96 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem badStateLogScope (e : Loaded load a) : Scoped .linuxRV a.b (badStateLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem badStreamLogScope (e : Loaded load a) : Scoped .linuxRV a.b (badStreamLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem repeatTestLogScope (e : Loaded load a) : Scoped .linuxRV a.b (repeatTestLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resultLogScope (e : Loaded load a) : Scoped .linuxRV a.b (resultLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 120 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 0 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 214) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 80 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 88 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 96 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 222) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roleLogScope (e : Loaded load a) : Scoped .linuxRV a.b (roleLog a.b a.input) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageArgsLogScope (e : Loaded load a) : Scoped .linuxRV a.b (stageArgsLog a.b) := by
  have len : (a.b.code .linuxRV).size = 228 := rfl
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((outputCell e).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 142) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((tagCell e).write))))) ?_
  exact Scoped.empty


end Quic.PeerStream.RISCV64
