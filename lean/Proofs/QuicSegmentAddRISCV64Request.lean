import Proofs.QuicSegmentAddRISCV64Reply


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m : Bytes} {g : Gap} {ns : List Nat}

theorem payloadBound (e : Loaded load a) (c : Cursor a.x m g.start g.link ns) :
    g.freshNode m < 2^64 := by
  by_cases empty : g.freshNode m = 0
  · rw [empty];decide
  obtain ⟨w,o,b,pick⟩ := c.selected empty
  have fit := (allocated_live pick).bounds.2.1
  have pos : 0 < g.requested := by unfold Gap.requested;omega
  have size := e.input.fits e.geometry
  unfold Gap.freshNode
  omega

def requestLog (b : Buffers) (q : Request) (g : Gap) (edge : Nat) (key : ChoiceInfo) :=
  ((chooseLog b q g edge ++ (stageLog b ++ launchLog b)).map Observation.step ++
    [.alloc (allocEvents b g key)]) ++ (replyLog b ++ emptyTestLog b).map Observation.step

theorem requestGap (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (it : Iteration a s 60 m g.start g.link) (o : Opening a.x ns g) :
    let es := requestLog a.b a.x.request g (nextStart a.x ns) (choiceInfo m g.requested)
    ∃ t, Route engine .linuxRV a.b (children a) es s t ∧
      Reply a t m g (g.freshNode m) (if g.freshNode m = 0 then 190 else 140) ∧
      cost es ≤ 1460 := by
  obtain ⟨u,r1,sc,d,short⟩ := chooseGap e c it o
  obtain ⟨v,r2,packed⟩ := stageGap e c (o.pending c) d
  obtain ⟨w,r3,k⟩ := launch e packed
  obtain ⟨y,h⟩ := allocate e k.ready k.stage
  obtain ⟨z,word⟩ := h.resume e k
  obtain ⟨u',r4,test⟩ := readReply e z word
  obtain ⟨t,r5,f⟩ := emptyTest e test (payloadBound e c)
  have before : Route engine .linuxRV a.b (children a)
      ((chooseLog a.b a.x.request g (nextStart a.x ns) ++ (stageLog a.b ++ launchLog a.b)).map Observation.step)
      s w := .block (r1.append (r2.append r3)) (sc.append ((stageScope e).append (launchScope e)))
  refine ⟨t,(before.append (h.path e k.ready)).append
    (.block (r4.append r5) ((replyScope e).append (emptyTestScope e))),f,?_⟩
  dsimp only [requestLog]
  rw [cost_append,cost_append,cost_one,cost_steps,cost_steps,List.length_append]
  have first : (stageLog a.b ++ launchLog a.b).length ≤ 12 := by apply Nat.le_of_ble_eq_true;rfl
  have last : (replyLog a.b ++ emptyTestLog a.b).length ≤ 4 := by apply Nat.le_of_ble_eq_true;rfl
  have limit := h.bound
  simp only [Observation.cost]
  omega

def exhaustedLog (b : Buffers) (q : Request) (g : Gap) (edge : Nat) (key : ChoiceInfo) :=
  requestLog b q g edge key ++ (failureLog b ++ (writeLog b ++ exitLog b)).map Observation.step

theorem exhaustedStep (e : Loaded load a) (c : Cursor a.x m g.start g.link ns)
    (it : Iteration a s 60 m g.start g.link) (o : Opening a.x ns g) (empty : g.freshNode m = 0) :
    let es := exhaustedLog a.b a.x.request g (nextStart a.x ns) (choiceInfo m g.requested)
    ∃ t, Route engine .linuxRV a.b (children a) es s t ∧ Final a t ∧ cost es ≤ 1600 := by
  obtain ⟨u,path,d,limit⟩ := requestGap e c it o
  rw [if_pos empty] at d
  have eq : allocatedArena m g = m := by
    unfold Gap.freshNode at empty
    unfold allocatedArena HeapAlloc.Result.after
    rw [HeapAlloc.zero_means_no_writes c.heap empty];rfl
  have arena := d.iter.arena
  rw [eq] at arena
  obtain ⟨t,r,f⟩ := failure e d.iter.active arena (c.exhausted (o.pending c) empty)
  refine ⟨t,path.append (.block r ((failureScope e).append ((writeScope e).append (exitScope e)))),f,?_⟩
  dsimp only [exhaustedLog]
  rw [cost_append,cost_steps]
  have small : (failureLog a.b ++ (writeLog a.b ++ exitLog a.b)).length ≤ 32 := by
    apply Nat.le_of_ble_eq_true;rfl
  omega

end Quic.SegmentAdd.RISCV64
