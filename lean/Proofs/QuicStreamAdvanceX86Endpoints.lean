import Proofs.QuicStreamAdvanceX86Loans
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

theorem stackOut (e : Loaded l a) {v : Address} (hit : (buffers a).stateRegion.Contains v)
    {i : Nat} (bound : i < 8) : frame (buffers a) + BitVec.ofNat 64 i ≠ v := by
  intro eq
  have sub := stack_inside e.geometry (off := 0) (width := 8) (by decide) (by decide)
  have here := offset_in e.geometry.stackValid sub bound
  rw [show frame (buffers a) + BitVec.ofNat 64 0 = frame (buffers a) by bv_omega,eq] at here
  exact e.geometry.stateApart _ (List.mem_cons_self) v hit here

theorem removeCore (e : Loaded l a) (srv : Services a d)
    (mem : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem)
    (pc : s.rip = d.actualEntry) (live : s.ms = none)
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (sp : s.regs.rsp = frame (buffers a))
    (ret : Quic.RangesRemove.X86_64.returnAddress s = l.actualEntry + 97)
    (cap : (R.capacity s).toNat = 6) :
    R.CallEntry d.actualEntry s := by
  have fit := list_head e.geometry (tableFit a)
  have head : (buffers a).stateRegion.Contains (listPtr (buffers a) (streamKey a)) :=
    ⟨fit.1,fit.2⟩
  have can (i : Nat) (hi : i < 73) := (e.removeExecutable _ (remove_contains e srv hi)).2
  refine ⟨remove_code e srv mem,live,pc,can 21 (by decide),can 60 (by decide),
    can 67 (by decide),?_,?_,?_,?_,Or.inr cap⟩
  · rw [ret]
    have eq : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
    rw [eq]
    exact canonical_code e 97 (by decide)
  · rw [arg]
    intro j hj
    exact no_remove_alias e srv head hj
  · rw [arg]
    intro i hi
    rw [sp]
    exact stackOut e head hi
  · intro cursor bound half edge
    rw [cap] at bound
    have cell := list_cell e.geometry (tableFit a) bound edge
    dsimp only
    rw [arg]
    constructor
    · intro i hi j hj
      exact no_remove_alias e srv (offset_in e.geometry.stateValid cell hi) hj
    · intro i hi j hj
      rw [sp]
      exact stackOut e (offset_in e.geometry.stateValid cell hj) hi

end Quic.StreamAdvance.X86_64
