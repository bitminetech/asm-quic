import Proofs.QuicStreamFreeRISCV64Compare
import Proofs.QuicStreamFreeRISCV64Replace
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {i j : Nat} {v : Address}

def atPhase (a : Invocation) (ph : Phase) (m : Bytes) (s : RAMMachine) : Prop :=
  match ph with
  | .enter => s = a.initial ∧ m = original a
  | .returned => Done a m s
  | .seek i => Control a m s ∧ s.regs.get? .PC = some (position (buffers a) (.seek i)) ∧ Wanted a s ∧ Candidate s i
  | .index => Control a m s ∧ s.regs.get? .PC = some (position (buffers a) .index)
  | .loop rx => Control a m s ∧ s.regs.get? .PC = some (position (buffers a) (.loop rx))
  | .unlinked => Control a m s ∧ s.regs.get? .PC = some (position (buffers a) .unlinked)

theorem unlink_head (e : Loaded load a) (h : atPhase a .index m s)
    (d : Directory a.input.layout m a.input.heap.start)
    (link : readLE m a.input.layout.root 8 = j) :
    ∃ t, Runs a (trace (publicKey a.input) (.index j)) s t ∧
      atPhase a (afterCompare a.input.layout j) (afterLink a.input.layout m a.input.layout.root j) t := by
  obtain ⟨c,pc⟩ := h
  obtain ⟨u,r0,ctl,atRead,value⟩ := get_index e c pc d
  obtain ⟨y,r1,seen⟩ := read_head e ctl atRead value link
  have small : j < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  obtain ⟨z,r2,control,loc,goal,candidate⟩ := compare_head e seen small
  have part := r1.append r2
  rw [List.take_append_drop] at part
  have path := r0.append part
  change ∃ t, Runs a ((reverseLog (buffers a) ++ indexLog (buffers a) ++
      compareLog (buffers a) a.input.layout) ++ (if j = a.input.layout.index then replaceHead (buffers a) a.input.layout else [])) s t ∧ _
  unfold afterCompare afterLink
  by_cases eq : j = a.input.layout.index
  · rw [if_pos eq] at loc
    simp only [if_pos eq]
    obtain ⟨t,run,endState,atClear⟩ := replace_head e control loc d
    exact ⟨t,path.append run,endState,atClear⟩
  · rw [if_neg eq] at loc
    simp only [if_neg eq,List.append_nil]
    exact ⟨z,path,control,loc,goal,candidate⟩

theorem unlink_next (e : Loaded load a) (h : atPhase a (.seek i) m s)
    (d : Directory a.input.layout m a.input.heap.start)
    (valid : i < a.input.layout.streams) (link : readLE m (a.input.layout.next i) 8 = j) :
    ∃ t, Runs a (trace (publicKey a.input) (.seek i j)) s t ∧
      atPhase a (afterCompare a.input.layout j) (afterLink a.input.layout m (a.input.layout.next i) j) t := by
  obtain ⟨c,pc,wanted,x⟩ := h
  obtain ⟨u,r0,ctl,atRead,value,keep⟩ := get_slot e c pc d valid x wanted
  obtain ⟨y,r1,seen⟩ := read_next e ctl atRead value valid keep link
  have small : j < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  obtain ⟨z,r2,control,loc,goal,candidate,slot⟩ := compare_next e seen small
  have part := r1.append r2
  rw [List.take_append_drop] at part
  have path := r0.append part
  change ∃ t, Runs a ((seekLog (buffers a) ++ slotLog (buffers a) ++
      nextLog (buffers a) a.input.layout i) ++ (if j = a.input.layout.index then replaceNext (buffers a) a.input.layout i else [])) s t ∧ _
  unfold afterCompare afterLink
  by_cases eq : j = a.input.layout.index
  · rw [if_pos eq] at loc
    simp only [if_pos eq]
    obtain ⟨t,run,endState,atClear⟩ := replace_next e control loc d valid slot
    exact ⟨t,path.append run,endState,atClear⟩
  · rw [if_neg eq] at loc
    simp only [if_neg eq,List.append_nil]
    exact ⟨z,path,control,loc,goal,candidate⟩

theorem simulate (e : Loaded load a) {ph op next out}
    (step : Segment a.input.layout (buffers a).extent a.input.heap.start ph m op next out)
    (here : atPhase a ph m s) :
    ∃ t, Runs a (trace (publicKey a.input) op) s t ∧ atPhase a next out t := by
  cases step with
  | enter _ =>
    obtain ⟨rfl,rfl⟩ := here
    exact enter_loop e
  | pop head link bounds heap own =>
    obtain ⟨b,pick⟩ := own
    exact pop_loop e here.1 here.2 head link bounds heap pick
  | @empty _ rx done =>
    obtain ⟨t,run,control,pc⟩ := empty_loop e here.1 here.2 done
    refine ⟨t,run,?_⟩
    cases rx <;> exact ⟨control,pc⟩
  | index d head => exact unlink_head e here d head
  | seek d valid next => exact unlink_next e here d valid next
  | clear => exact clear_exit e here.1 here.2

end Quic.StreamFree.RISCV64
