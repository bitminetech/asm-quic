import Proofs.QuicAppFramesFold
import Proofs.QuicAppFramesRISCV64ThroughWriter
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV} {m : Bytes} {xs : List Slot}

def Walk (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) :
    List Slot → Quic.AppFrames.State → List (Observation StreamLog) → Prop
  | [], _, es => es = (testIndexLog a.b).map Observation.step
  | .unassigned i :: rest, q, es =>
    ∃ tail, es = throughIndexLog WriterLog a.b a.calls (.unassigned i) ++ tail ∧
      Walk a layout ring rest q tail
  | .assigned src f ls :: rest, q, es =>
    let job : Stream := ⟨src,originalView a.b (bytes a a.initial),f,ls⟩
    ∃ log tail, es = throughIndexLog WriterLog a.b a.calls (.assigned src f ls) ++
        (dispatchLog a.b log ++ tail) ∧
      WriterObserved a layout ring q job log ∧
      Walk a layout ring rest (AppFrames.visit (readRequest a.b (bytes a a.initial)) q (.assigned job)) tail

theorem walkStreams (e : Loaded l a) (idx : IndexImage a) (z : WriterImage a layout ring)
    (sub : ∀ y ∈ xs, y ∈ a.b.slots) (unique : (xs.map Registered.Slot.index).Nodup)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q xs)
    (h : AtIndex l a s m q.wire.length (head xs)) :
    ∃ (t : RAMMachine) (out : Bytes) (es : List (Observation StreamLog)),
      let final := scan a.b (bytes a a.initial) q xs
      Route engine .linuxRV a.b (streamChildren a layout ring) es s t ∧
      Walk a layout ring xs q es ∧
      cost (streamCharge .linuxRV) es ≤ scanBudget a.b.q.arena xs ∧
      Active l a t 732 final.wire.length ∧
      Installed .linuxRV a.b out (bytes a t) (dataSlots a) ∧
      DataView .linuxRV a.b (bytes a a.initial) out final [] := by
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
    have charge : cost (streamCharge .linuxRV) (throughIndexLog WriterLog a.b a.calls x) = 22 :=
      throughIndexCost (writerCost .linuxRV) a.b a.calls x
    cases x with
    | unassigned i =>
      obtain ⟨u,first,active,bank,next,_⟩ :=
        throughIndex e idx (writerChild a layout ring) hx h table data.chain.1 data.chain.2.1
      rw [if_pos rfl] at active
      obtain ⟨t,out,es,path,walk,bound,final,kept,done⟩ :=
        ih rest nodup data.unassigned ⟨active,bank,next⟩
      refine ⟨t,out,throughIndexLog WriterLog a.b a.calls (.unassigned i) ++ es,first.append path,?_,?_,final,kept,done⟩
      · rw [Walk];exact ⟨es,rfl,walk⟩
      · rw [costAppend,charge,scanBudget]
        exact Nat.add_le_add_left bound _
    | assigned src f ls =>
      let job : Stream := ⟨src,originalView a.b (bytes a a.initial),f,ls⟩
      have fields : Assigned (a.b.stream src.slot) (wordAt m) src f ls := data.chain.2.1
      obtain ⟨u,first,active,bank,next,ptr⟩ :=
        throughIndex e idx (writerChild a layout ring) hx h table data.chain.1 fields.id
      rw [if_neg (assignedId src)] at active
      obtain ⟨v,w,log,run,obs,spent,updated,ready⟩ :=
        throughWriter (job := job) e z active bank next ptr data hx rfl later
      obtain ⟨t,out,es,path,walk,bound,final,kept,done⟩ := ih rest nodup updated ready
      refine ⟨t,out,throughIndexLog WriterLog a.b a.calls (.assigned src f ls) ++ (dispatchLog a.b log ++ es),first.append (run.append path),?_,?_,final,kept,done⟩
      · rw [Walk];exact ⟨log,es,rfl,obs,walk⟩
      · rw [costAppend,costAppend,charge,scanBudget,Nat.add_assoc 22]
        exact Nat.add_le_add_left (Nat.add_le_add spent bound) _

end Quic.AppFrames.RISCV64
