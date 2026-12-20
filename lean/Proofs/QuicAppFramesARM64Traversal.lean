import Proofs.QuicAppFramesFold
import Proofs.QuicAppFramesARM64ThroughWriter
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile} {m : Bytes} {xs : List Slot}

def Walk (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) :
    List Slot → Quic.AppFrames.State → List (Observation StreamLog) → Prop
  | [], _, es => es = (testIndexLog a.b).map Observation.step
  | .unassigned i :: rest, q, es =>
    ∃ tail, es = throughIndexLog WriterLog os.profile a.b a.calls (.unassigned i) ++ tail ∧
      Walk a layout ring rest q tail
  | .assigned src f ls :: rest, q, es =>
    let job : Stream := ⟨src,originalView a.b (bytes a.initial.mem),f,ls⟩
    ∃ log tail, es = throughIndexLog WriterLog os.profile a.b a.calls (.assigned src f ls) ++
        (dispatchLog os.profile a.b log ++ tail) ∧
      WriterObserved a layout ring q job log ∧
      Walk a layout ring rest (AppFrames.visit (readRequest a.b (bytes a.initial.mem)) q (.assigned job)) tail

theorem walkStreams (e : Loaded l a) (idx : IndexImage a) (z : WriterImage a layout ring)
    (sub : ∀ y ∈ xs, y ∈ a.b.slots) (unique : (xs.map Registered.Slot.index).Nodup)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q xs)
    (h : AtIndex a s m q.wire.length (head xs)) :
    ∃ (t : Arm64.State) (out : Bytes) (es : List (Observation StreamLog)),
      let final := scan a.b (bytes a.initial.mem) q xs
      Route engine os.profile a.b (streamChildren a layout ring) es s t ∧
      Walk a layout ring xs q es ∧
      cost (streamCharge os.profile) es ≤ scanBudget a.b.q.arena xs ∧
      Active a t 892 final.wire.length ∧
      Installed os.profile a.b out (bytes t.mem) (dataSlots a) ∧
      DataView os.profile a.b (bytes a.initial.mem) out final [] := by
  induction xs generalizing q s m with
  | nil =>
    obtain ⟨t,path,active,kept⟩ := endIndex e (streamChildren a layout ring) h
    refine ⟨t,m,_,path,rfl,?_,active,kept,data⟩
    change 2 ≤ 3
    decide
  | cons x xs ih =>
    have hx := sub x List.mem_cons_self
    have later := tailFresh unique sub
    have rest := fun y hy => (later y hy).1
    have nodup := (List.nodup_cons.mp unique).2
    have table : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table := by
      rw [← data.table,BitVec.ofNat_toNat];rfl
    have charge : cost (streamCharge os.profile) (throughIndexLog WriterLog os.profile a.b a.calls x) = 22 :=
      throughIndexCost (writerCost os.profile) os.profile a.b a.calls x
    cases x with
    | unassigned i =>
      obtain ⟨u,first,active,bank,next,_⟩ :=
        throughIndex e idx (writerChild a layout ring) hx h table data.chain.1 data.chain.2.1
      rw [if_pos rfl] at active
      obtain ⟨t,out,es,path,walk,bound,final,kept,done⟩ :=
        ih rest nodup data.unassigned ⟨active,bank,next⟩
      refine ⟨t,out,throughIndexLog WriterLog os.profile a.b a.calls (.unassigned i) ++ es,first.append path,?_,?_,final,kept,done⟩
      · rw [Walk];exact ⟨es,rfl,walk⟩
      · rw [costAppend,charge,scanBudget]
        exact Nat.add_le_add_left bound _
    | assigned src f ls =>
      let job : Stream := ⟨src,originalView a.b (bytes a.initial.mem),f,ls⟩
      have fields : Assigned (a.b.stream src.slot) (wordAt m) src f ls := data.chain.2.1
      obtain ⟨u,first,active,bank,next,ptr⟩ :=
        throughIndex e idx (writerChild a layout ring) hx h table data.chain.1 fields.id
      rw [if_neg (assignedId src)] at active
      obtain ⟨v,w,log,run,obs,spent,updated,ready⟩ :=
        throughWriter (job := job) e z active bank next ptr data hx rfl later
      obtain ⟨t,out,es,path,walk,bound,final,kept,done⟩ := ih rest nodup updated ready
      refine ⟨t,out,throughIndexLog WriterLog os.profile a.b a.calls (.assigned src f ls) ++ (dispatchLog os.profile a.b log ++ es),first.append (run.append path),?_,?_,final,kept,done⟩
      · rw [Walk];exact ⟨log,es,rfl,obs,walk⟩
      · rw [costAppend,costAppend,charge,scanBudget,Nat.add_assoc 22]
        exact Nat.add_le_add_left (Nat.add_le_add spent bound) _

end Quic.AppFrames.ARM64
