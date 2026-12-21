import Expected.QuicFramesOutARM64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutARM64ClosingCase
import Proofs.QuicFramesOutARM64ThroughData

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


variable {ring : Load os.profile}


def closeLabel : Sum SpaceLog (Sum PutLog Empty) → FullLog
  | .inl xs => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl xs)))))))))
  | .inr (.inl xs) => .inr (.inr (.inr (.inl xs)))
  | .inr (.inr x) => Empty.elim x

noncomputable def closeEvents (a : Invocation os) :=
  (closingTrace Empty a).map (relabel closeLabel)

theorem closeEventsBound (a : Invocation os) :
    cost (fullCharge os.profile) (closeEvents a) ≤ budget a.b := by
  rw [closeEvents,costRelabel (fullCharge os.profile) (spaceCharge (varintCharge (Empty.elim : Empty → Nat)))
    closeLabel (by rintro (x|x|x); · rfl
                   · rfl
                   · cases x)]
  exact Nat.le_trans (closingBound Empty.elim a) (by unfold budget;omega)

theorem closeEventsReturn (e : Loaded l a) (img : Images a d ring) (phase : a.b.phase = 3) :
    ∃ t, Returned a (children img) (closeEvents a) t := by
  obtain ⟨t,done⟩ := closingReturn e img.space img.put noChildren phase
  have run : Route engine os.profile a.b (children img) (closeEvents a) a.initial t := by
    refine done.route.inject (d := children img) closeLabel ?_ ?_
    · intro k u v h
      cases k <;> first | exact fun _ => Iff.rfl | exact False.elim h
    · intro k u v log raw h
      cases k
      case space =>
        rcases log with x|x
        · exact h
        · exact False.elim h
      case varint =>
        rcases log with x|x|x
        · exact False.elim h
        · exact h
        · cases x
      all_goals exact False.elim raw
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic (congrArg some done.abi.1)
  exact ⟨t,run,done.frame,done.abi,done.value,done.delivered,done.keep,first,unique⟩

end Quic.FramesOut.ARM64
