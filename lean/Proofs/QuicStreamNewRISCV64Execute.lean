import Proofs.QuicStreamNewRISCV64Retained
import Proofs.QuicStreamNewRISCV64Exit

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

structure Allocated (a : Invocation) (s : RAMMachine) : Prop where
  control : Control a (afterAlloc a.input.layout (original a)) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 60)
  status : HasWord s 10 (StreamNew.status a.input.layout (original a))
  req : HasWord s 8 ((buffers a).offset)
  base : HasWord s 20 (ptr (buffers a) a.input.layout.base.table)
  output : ∀ d, selected a.input.layout (original a) = some d →
    wordAt (bytes a s) (outputCell (buffers a)) = BitVec.ofNat 64 d

def allocEvents (a : Invocation) :=
  allocationLog (buffers a) a.input.layout (selected a.input.layout (original a))

theorem execute_allocator (e : Loaded load a) (k : AllocCall a s) :
    ∃ t, Runs a (allocEvents a) s t ∧ Allocated a t ∧
      Scoped .linuxRV (buffers a) (allocEvents a) ∧
      (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
  have entry := alloc_entry e k
  have same := k.key_eq e
  obtain ⟨t,steps,back,status,_,pres⟩ := Quic.AllocSlot.RISCV64.callPresent entry
  have cert := certificate (a := a) entry steps back
  rw [same] at cert steps status
  obtain ⟨view,spill,output,outside,scope⟩ := allocation_result e k cert
  have run : Runs a (allocEvents a) s t :=
    alloc_steps e steps (fun _ _ _ _ _ => entry) (alloc_away (allocKey a))
  have bound : (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
    unfold allocEvents allocationLog
    rw [List.length_map]
    exact cert.limit
  refine ⟨t,run,?_,scope,bound⟩
  have pc : t.regs.get? .PC = some (address (buffers a).entry 60) := by

    rw [alloc_continuation e] at back
    exact back
  obtain ⟨f,sp,state,req,base⟩ := control_after k pres
  exact ⟨⟨⟨f,outside⟩,view,spill,sp,state⟩,pc,status,req,base,output⟩

end Quic.StreamNew.RISCV64
