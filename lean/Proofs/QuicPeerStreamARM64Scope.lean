import Proofs.QuicPeerStreamARM64LastSlot
import Proofs.QuicPeerStreamScope

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 128) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem stateRead (e : Loaded load a) (d : Nat) (fit : d ≤ 2184) (align : d % 8 = 0) :
    inside a.b.arena (connPtr a.input + BitVec.ofNat 64 d) 8 :=
  (View.paramField (mem := original a) (fun _ _ => rfl) e.geometry a.input fit align).insideState

theorem tableRead (e : Loaded load a) : inside a.b.arena (a.b.state + 928) 8 := by
  have lo := a.input.input.bounds.root_fit
  have hi := a.input.input.bounds.extent
  unfold Quic.HeapAlloc.fixedBytes at lo hi
  exact inside_offset e.geometry.state (d := 928) (by change 928 + 8 ≤ a.b.extent; omega) (by decide)

theorem stageCell (e : Loaded load a) :
    inside (a.b.scratch os.profile) (a.b.lookupOut os.profile) 16 := by
  rw [← idAddr a]
  exact localCell e 104 16 (by decide) (by decide)

theorem argsLogScope (e : Loaded load a) : Scoped os.profile a.b (argsLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bumpLogScope (e : Loaded load a) : Scoped os.profile a.b (bumpLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem statusLogScope (e : Loaded load a) : Scoped os.profile a.b (statusLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedLogScope (e : Loaded load a) : Scoped os.profile a.b (exhaustedLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped os.profile a.b (connectLog a.b os) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (e.geometry.locals.1))))) ?_
  exact Scoped.empty

theorem maskLogScope (e : Loaded load a) : Scoped os.profile a.b (maskLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem numberLogScope (e : Loaded load a) : Scoped os.profile a.b (numberLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) : Scoped os.profile a.b (publishLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) : Scoped os.profile a.b (gateLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem invokeLogScope (e : Loaded load a) : Scoped os.profile a.b (invokeLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) : Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lastSlotLogScope (e : Loaded load a) : Scoped os.profile a.b (lastSlotLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2184 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (tableRead e))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem localCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (localCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2152 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (limitCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2168 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem openCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (openCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem badStateLogScope (e : Loaded load a) : Scoped os.profile a.b (badStateLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem badStreamLogScope (e : Loaded load a) : Scoped os.profile a.b (badStreamLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem repeatTestLogScope (e : Loaded load a) : Scoped os.profile a.b (repeatTestLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resultLogScope (e : Loaded load a) : Scoped os.profile a.b (resultLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 104 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 80 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 64 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 48 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 32 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 16 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 0 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roleLogScope (e : Loaded load a) : Scoped os.profile a.b (roleLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageArgsLogScope (e : Loaded load a) : Scoped os.profile a.b (stageArgsLog a.b os) := by
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (stageCell e))))) ?_
  exact Scoped.empty


end Quic.PeerStream.ARM64
