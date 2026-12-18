import Proofs.QuicSegmentAddARM64Clip


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def chooseLog (b : Buffers) (_q : Request) (g : Gap) (_edge : Nat) :=
  if g.successor = 0 then probeLog b g.link ++ tailLog b
  else aheadLog b g.link g.successor ++ clipLog b

theorem chooseGap (e : Loaded load a) {g : Gap} {m : Bytes} {ns : List Nat}
    (c : Cursor a.x m g.start g.link ns)
    (it : Iteration a s 56 m g.start g.link) (o : Opening a.x ns g) :
    ∃ t, Runs a (chooseLog a.b a.x.request g (nextStart a.x ns)) s t ∧
      Scoped os.profile a.b (chooseLog a.b a.x.request g (nextStart a.x ns)) ∧
      Chosen a t m g ∧ (chooseLog a.b a.x.request g (nextStart a.x ns)).length ≤ 40 := by
  cases o with
  | @last pos anchor more =>
    obtain ⟨u,r,scope,l⟩ := probe e c it more
    rw [show StreamDropRx.first [] = 0 from rfl,if_pos rfl] at l
    obtain ⟨t,q,chosen⟩ := tailChoice e l
    simp only [chooseLog,if_true]
    refine ⟨t,r.append q,scope.append (tailScope e),chosen,?_⟩
    apply Nat.le_of_ble_eq_true; rfl
  | @before pos anchor n ns more lt =>
    obtain ⟨nz,_,lo,hi⟩ := headBounds e c
    obtain ⟨u,r,scope,d⟩ := ahead e c it more (Nat.lt_trans lt lo)
    rw [if_pos lt] at d
    obtain ⟨t,q,chosen⟩ := clipChoice e d (Nat.lt_trans lo hi)
    simp only [chooseLog,nextStart,if_neg (Nat.ne_of_gt nz)]
    refine ⟨t,r.append q,scope.append (clipScope e),chosen,?_⟩
    apply Nat.le_of_ble_eq_true; rfl

end Quic.SegmentAdd.ARM64
