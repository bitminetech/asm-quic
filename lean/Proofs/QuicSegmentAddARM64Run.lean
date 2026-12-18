import Proofs.QuicSegmentAddARM64Loop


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


variable {m : Bytes} {g : Gap} {ns : List Nat} {pos anchor : Nat} {ms : List Move}

def insertedLog (os : OS) (b : Buffers) (q : Request) (g : Gap) (edge : Nat) (key : ChoiceInfo) (node : Nat) :=
  requestLog os b q g edge key ++
    (headerLog b g node ++ (copyLog b q g node 0 g.length ++ resumeLog b)).map Observation.step

theorem insertedStep (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (it : Iteration a s 56 m g.start g.link) (o : Opening a.x ns g) (ok : g.freshNode m ≠ 0) :
    let es := insertedLog os a.b a.x.request g (nextStart a.x ns) (choiceInfo m g.requested) (g.freshNode m)
    ∃ t, Route engine os.profile a.b (children a) es s t ∧
      Iteration a t 56 (g.after a.x.request a.x.data m) g.stop (g.freshNode m) ∧
      cost es ≤ 1600 + 8*g.length := by
  obtain ⟨u,path,d,limit⟩ := requestGap e c it o
  rw [if_neg ok] at d
  have room := e.input.space e.geometry c (o.pending c) ok
  have pos : 0 < g.length := Nat.sub_pos_of_lt room.next
  obtain ⟨v,r,start⟩ := publishHeader e room d
  obtain ⟨w,q,f,done⟩ := copyLoop (n := g.length) e room start.start pos (Nat.zero_add _)
  obtain ⟨t,z,next⟩ := resumeWalk e room done
  refine ⟨t,path.append (.block (r.append (q.append z))
    ((headerScope e room).append (f.append (resumeScope e)))),next,?_⟩
  dsimp only [insertedLog]
  rw [cost_append,cost_steps,List.length_append,List.length_append,copyLength]
  have head : (headerLog a.b g (g.freshNode m)).length ≤ 12 := by apply Nat.le_of_ble_eq_true;rfl
  have tail : (resumeLog a.b).length = 2 := rfl
  omega

def moveTrace (os : OS) (b : Buffers) (q : Request) : Move → List Observation
  | .finish => finishLog b
  | .covered anchor n => coveredEndLog b anchor n
  | .skip anchor pos n edge => skipLog b anchor pos n edge
  | .exhausted g edge key => exhaustedLog os b q g edge key
  | .inserted g edge key n => insertedLog os b q g edge key n

theorem runWalk (e : Loaded load a) (w : Walk a.x m pos anchor ns ms)
    (c : Cursor a.x m pos anchor ns) (it : Iteration a s 56 m pos anchor) :
    let es := ms.flatMap (moveTrace os a.b a.x.request)
    ∃ t, Route engine os.profile a.b (children a) es s t ∧ Final a t ∧ cost es ≤ budget a.x ns anchor pos := by
  induction w generalizing s with
  | finish done =>
    obtain ⟨t,r,f,bd⟩ := finishStep e c it done
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,moveTrace]
    exact ⟨t,r,f,by unfold budget;omega⟩
  | covered more le done =>
    obtain ⟨t,r,f,bd⟩ := coveredStep e c it more le done
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,moveTrace]
    exact ⟨t,r,f,by unfold budget;omega⟩
  | skip more le lt _ ih =>
    obtain ⟨u,r,next,bd⟩ := skipStepPath e c it more le lt
    obtain ⟨t,q,f,tail⟩ := ih (c.advance more le lt) next
    simp only [List.flatMap_cons,moveTrace]
    refine ⟨t,r.append q,f,?_⟩
    rw [cost_append]
    have dec := c.decreases more le
    unfold budget at tail ⊢
    omega
  | exhausted o empty =>
    obtain ⟨t,r,f,bd⟩ := exhaustedStep e c it o empty
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,moveTrace]
    exact ⟨t,r,f,by unfold budget;omega⟩
  | @inserted m ns g ms o ok _ ih =>
    obtain ⟨u,r,next,bd⟩ := insertedStep e c it o ok
    obtain ⟨_,_,_,pick⟩ := c.selected ok
    have p := o.pending c
    obtain ⟨t,q,f,tail⟩ := ih (c.insert p (e.input.fits e.geometry) pick) next
    simp only [List.flatMap_cons,moveTrace]
    refine ⟨t,r.append q,f,?_⟩
    rw [cost_append]
    have dec := p.decreases (g.freshNode m)
    have lo := p.nonempty
    have hi := p.stop
    unfold budget at tail ⊢
    unfold Gap.length at bd
    omega

end Quic.SegmentAdd.ARM64
