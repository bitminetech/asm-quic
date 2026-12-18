import Proofs.QuicPeerStreamX86LastSlot
import Proofs.QuicPeerStreamScope

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 88) (pos : 0 < w) :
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

theorem pushed (e : Loaded load a) (d : Nat) (fit : 8 ≤ d) (hi : d ≤ 48) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (88-d) := by
    unfold frameBase
    have eq : BitVec.ofNat 64 d + BitVec.ofNat 64 (88-d) = 88 := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show d ≤ 88 by omega)]; rfl
    rw [← eq]; bv_omega
  rw [addr]
  exact localCell e _ _ (by omega) (by decide)

theorem argsLogScope (e : Loaded load a) : Scoped os.profile a.b (argsLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 53) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bumpLogScope (e : Loaded load a) : Scoped os.profile a.b (bumpLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 175) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem statusLogScope (e : Loaded load a) : Scoped os.profile a.b (statusLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 173) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedLogScope (e : Loaded load a) : Scoped os.profile a.b (exhaustedLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 215) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped os.profile a.b (connectLog a.b os) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 17) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 23) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (e.geometry.locals.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 27) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.2.1))) ?_
  exact Scoped.empty

theorem maskLogScope (_e : Loaded load a) : Scoped os.profile a.b (maskLog a.b) := Scoped.empty

theorem numberLogScope (e : Loaded load a) : Scoped os.profile a.b (numberLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publishLogScope (e : Loaded load a) : Scoped os.profile a.b (publishLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 217) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 221) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 225) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem gateLogScope (e : Loaded load a) : Scoped os.profile a.b (gateLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem invokeLogScope (e : Loaded load a) : Scoped os.profile a.b (invokeLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 159) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 162) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 165) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) : Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem lastSlotLogScope (e : Loaded load a) : Scoped os.profile a.b (lastSlotLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 11) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2184 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 201) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (tableRead e))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem localCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (localCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2152 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 103) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (limitCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 119) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2168 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem openCheckLogScope (e : Loaded load a) : Scoped os.profile a.b (openCheckLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 2160 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 135) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 32 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 40 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 48 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem badStateLogScope (e : Loaded load a) : Scoped os.profile a.b (badStateLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 105) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem badStreamLogScope (e : Loaded load a) : Scoped os.profile a.b (badStreamLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 117) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem repeatTestLogScope (e : Loaded load a) : Scoped os.profile a.b (repeatTestLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 185) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resultLogScope (e : Loaded load a) : Scoped os.profile a.b (resultLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 63) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 227) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 231) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 48 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 233) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 40 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 235) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 32 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 237) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 24 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 239) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushed e 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 241) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

theorem roleLogScope (e : Loaded load a) : Scoped os.profile a.b (roleLog a.b a.input) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 83) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 87) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (stateRead e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageArgsLogScope (e : Loaded load a) : Scoped os.profile a.b (stageArgsLog a.b os) := by
  have len : (a.b.code os.profile).size = 242 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 145) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((outputCell e).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 9) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((tagCell e).write))))) ?_
  exact Scoped.empty


end Quic.PeerStream.X86_64
