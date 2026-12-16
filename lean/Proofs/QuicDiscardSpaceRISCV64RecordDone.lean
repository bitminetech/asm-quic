import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordGrant
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (Guest Frame model Grants ABI ScratchRegister)

/-- The timer spills s2 and s4.  Establish both register values through the
    intervening heap calls even though discard no longer uses them directly. -/
def TimerRegs (s : RAMMachine) : Prop :=
  ∃ x y, HasWord s 18 x ∧ HasWord s 20 y

theorem TimerRegs.set {base value : Address} {off dst : Nat} (r : TimerRegs s)
    (d18 : xreg 18 ≠ xreg dst) (d20 : xreg 20 ≠ xreg dst) :
    TimerRegs (regStep base off s dst value) := by
  obtain ⟨x,y,hx,hy⟩ := r
  exact ⟨x,y,regStep_keeps hx d18 (by decide) (by decide),regStep_keeps hy d20 (by decide) (by decide)⟩

theorem TimerRegs.stored {base addr : Address} {off w : Nat} {data : BitVec (8*w)}
    (r : TimerRegs s) : TimerRegs (storeStep base off s addr w data) := by
  obtain ⟨x,y,hx,hy⟩ := r
  exact ⟨x,y,store_keeps hx (by decide) (by decide),store_keeps hy (by decide) (by decide)⟩

theorem TimerRegs.launched (r : TimerRegs s) (p : Buffers) (k : Site) :
    TimerRegs (launch p k s) := by
  obtain ⟨x,y,hx,hy⟩ := r
  exact ⟨x,y,launch_word p k hx (by decide) (by decide) (by decide),
    launch_word p k hy (by decide) (by decide) (by decide)⟩

theorem RecordsStart.resumed (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) {es : List RecordEvent}
    (w : DropSpaceRecords.Registered.Witness model (h.call e z live) t es) :
    Control a t ∧ t.regs.get? .PC = some (linkPC (buffers a) .records) ∧
    HasWord t 10 0 ∧ HasWord t 25 (buffers a).state ∧
    HasWord t 9 (connection a) ∧ HasWord t 19 (pn a) ∧ TimerRegs t := by
  let g := recordGuest a d s
  have abi : ABI g t := w.abi
  have keep := abi.2.2.1
  have fixed : Frame g t := ⟨fun r hr => keep r (fun x => hr (.inl x)),w.frame,abi.2.2.2⟩
  have wr := record_frame (s := s) (t := t) e d w.frame
  have pc : t.regs.get? .PC = some (continuation (d.load .records)) := w.first.2
  have sp : t.regs.get? .x2 = some (frame (buffers a)) :=
    abi.2.1.trans (congrArg some (guest_sp a d s))
  refine ⟨⟨sp,child_frame e h.fixed fixed,h.saved.child e.geometry wr,
    h.writes.trans (wr.weaken fun _ => child_mutable)⟩,
    pc.trans (congrArg some (continuation_eq (bound_calls e d) .records)),w.result.1,?_,?_,?_,?_⟩
  · exact (keep .x25 (by unfold DropSpaceRecords.RISCV64.ScratchRegister;decide)).trans h.base
  · exact (keep .x9 (by unfold DropSpaceRecords.RISCV64.ScratchRegister;decide)).trans h.connPtr
  · exact (keep .x19 (by unfold DropSpaceRecords.RISCV64.ScratchRegister;decide)).trans h.ptr
  · refine ⟨reg s .x18,reg s .x20,?_,?_⟩
    · exact (keep .x18 (by unfold DropSpaceRecords.RISCV64.ScratchRegister;decide)).trans
        (present_record s .x18 (h.scratch .x18 (by simp)))
    · exact (keep .x20 (by unfold DropSpaceRecords.RISCV64.ScratchRegister;decide)).trans
        (present_record s .x20 (h.scratch .x20 (by simp)))

def recordData (a : Invocation) (d : Children l) :=
  recordInput (buffers a) d (arena a a.initial) (requestBytes (bytes a a.initial) (buffers a))

def recordTrace (a : Invocation) (d : Children l) :=
  DropSpaceRecords.RISCV64.schedule.events (recordData a d).key

structure Retired (a : Invocation) (t : RAMMachine) : Prop extends Control a t where
  pc : t.regs.get? .PC = some (linkPC (buffers a) .records)
  success : HasWord t 10 0
  base : HasWord t 25 (buffers a).state
  connPtr : HasWord t 9 (connection a)
  ptr : HasWord t 19 (pn a)
  timerRegs : TimerRegs t
  state : Same (buffers a).extent (arena a t)
    (DropSpaceRecords.run (mark (arena a a.initial) (req a))
      (requestBytes (bytes a a.initial) (buffers a))).1

theorem RecordsStart.retire (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) :
    ∃ t, RecordRun a d s (recordTrace a d) t ∧ Retired a t ∧
      (recordTrace a d).length ≤ DropSpaceRecords.stepLimit .linuxRV (recordData a d).r := by
  obtain ⟨es,t,run,w⟩ := h.total e z live
  obtain ⟨control,pc,status,base,conn,ptr,regs⟩ := h.resumed e z live w
  have trace : es = recordTrace a d := w.trace
  subst es
  refine ⟨t,run,⟨control,pc,status,base,conn,ptr,regs,?_⟩,?_⟩
  · have result := w.result.2.2
    dsimp only [DropSpaceRecords.RISCV64.model,RecordsStart.call,recordGuest] at result
    have same : DropSpaceRecords.Registered.Mirrors (mappedRead a.physical t) (buffers a).ram
        (DropSpaceRecords.run (recordData a d).data (recordData a d).raw).1 := by
      unfold recordData arena bytes
      exact result
    have out := mirror_result e.geometry (bytes_address a t) same
    unfold View at out
    dsimp only [recordData,recordInput,arena] at out
    dsimp only [Same,req,arena]
    exact out
  · exact w.steps

end Quic.DiscardSpace.Machine.RISCV64
