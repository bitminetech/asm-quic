import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86RecordCode
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

theorem record_sp (p : Buffers) (d : Children l) :
    (recordBuffers p d).sp = frame p - 8 := by
  cases os <;> rfl

def RecordsStart.call (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) : DropSpaceRecords.X86_64.Call (recordOS os) := by
  let p := buffers a
  let b := recordBuffers p d
  have g := e.geometry
  have valid := record_valid g d a.input live a.executable
  have link : b.ret = linkPC p .records := continuation_eq (bound_calls e d) _
  have entry : b.base = childEntry p .records := destination (bound_calls e d) _
  have sp : s.regs.rsp = b.sp := h.sp.trans (record_sp p d).symm
  refine ⟨recordInput p d (arena a a.initial) (requestBytes (bytes a.initial.mem) p),s,
    recordLoan p d a.executable,recordLayout p d a.input,recordLoad (d.load .records),?_,?_,
    h.code z,?_,h.input e,h.state,h.request,?_,h.pc.trans entry.symm,
    h.running,sp,record_align e,?_,z.outside,?_,?_,?_,?_,?_⟩
  · rw [record_profile];exact valid
  · cases os <;> exact h.placed e z.text
  · dsimp only [recordInput,recordBuffers]
    have node := h.node e
    unfold req at node
    exact node

  · exact (congrArg (s.mem.readSize .q) sp.symm).trans (h.link.trans link.symm)
  · exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · change canonical b.ret = true
    rw [link]
    exact canonical_code e (resumeOffset .records) (by decide)
  · intro i hi
    exact (e.readable _ (.inl (offset_in g.stateValid
      (show HeapFree.Registered.inside p.ram p.state p.extent from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi))).2
  · intro i hi
    exact (e.readable _ (.inr (.inl (offset_in g.inputValid
      (show HeapFree.Registered.inside p.input p.request 16 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)))).2
  · change DropSpaceRecords.X86_64.Canon (DropSpaceRecords.X86_64.stack (recordBuffers p d))
    rw [record_stack_eq]
    intro i hi
    exact (e.readable _ (.inr (.inr (offset_in g.stackValid
      (g.stack_read (record_stack g d).2.1) hi)))).2

  · intro r hr
    obtain ⟨ok,st,stack,rest⟩ := z.areas r hr
    refine ⟨ok,st,?_,rest⟩
    intro v hit inside
    change (Quic.DropSpaceRecords.X86_64.stack (recordBuffers p d)).Contains v at inside
    rw [record_stack_eq] at inside
    exact stack v hit (stack_in (in_record_stack g d inside))

end Quic.DiscardSpace.Machine.X86_64
