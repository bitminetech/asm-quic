import Proofs.QuicStreamTellPosted
import Proofs.QuicStreamTellRISCV64ActionAdmit
import Proofs.QuicActionRISCV64Trace

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 8000000


variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

open Quic.Action.Registered (expectedReads expectedWrites expectedReads_fit expectedWrites_fit)
open Quic.Action.RISCV64 (aligned)

variable {i : Fin 5} {count n : Nat}
theorem actionBytes (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (mappedRead a.physical s v) := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

variable {m : HeapAlloc.Bytes} {slots : List (Nat × Quic.Baseline.Address)} {kind : Address}

def actionTrace (a : Invocation) (i : Fin 5) (count n : Nat) :=
  Action.RISCV64.traceAt (actionKey .linuxRV a.b a.calls i count n)

structure ActionReturn (a : Invocation) (s t : RAMMachine) (i : Fin 5) : Prop where
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (continuation (a.calls (actionSite .linuxRV i)))
  value : t.regs.get? .x10 = some 0
  keep : ControlsAgree s t

theorem AtAction.execute (k : AtAction a s i) (e : Loaded l a) (z : ActionImage a)
    (data : ActionData .linuxRV a.b (bytes a s) kind count n)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, actionOut .linuxRV + 8 ≤ d ∨ d+8 ≤ actionOut .linuxRV)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (actionChildren a rest) [.nested .action (.inl (actionTrace a i count n))] s t ∧
      (actionTrace a i count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      ActionReturn a s t i ∧
      Installed .linuxRV a.b (posted a.b m kind count n) (bytes a t)
        ((actionOut .linuxRV,BitVec.ofNat 64 (24+count))::slots) := by
  have entry := k.establishEntry e z data
  have key := k.key e data
  obtain ⟨_,_,_,tag,_⟩ := k.words e.geometry data
  have value : Action.RISCV64.kind (actionInput a s) = kind := by
    change mappedBytes (mapping a s) (reg s .x11) 8 = _
    simp only [reg,k.request,Option.getD_some]
    exact tag
  obtain ⟨t,run,status,done,stop,resident,_⟩ := Action.RISCV64.reachedWithFrame entry
  rw [key] at run status done
  rw [value] at status done
  rw [data.commit] at status
  have path := actionRoute rest (k.pc) entry run
  have bound := Action.RISCV64.traceBound entry.geometry
  rw [key,if_pos (show (actionKey .linuxRV a.b a.calls i count n).fits from data.enough)] at bound
  have result := data.appended (t := bytes a t) e.geometry bank
    (actionBytes a s) (actionBytes a t) done fresh
  refine ⟨t,path,bound,⟨k.platform resident,stop,status,resident.1⟩,result⟩

end Quic.StreamTell.RISCV64
