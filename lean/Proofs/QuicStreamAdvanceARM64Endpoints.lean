import Proofs.QuicStreamAdvanceARM64Loans
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

theorem removeEndpoints (e : Loaded l a) (srv : Services a d) (ctl : Control a s) :
    Quic.RangesRemove.ARM64.EndpointPerm d.actualEntry
      (listPtr (buffers a) (streamKey a)) 6 s.mem := by
  intro cursor bound half edge
  have fit := list_cell e.geometry (tableFit a) bound edge
  refine ⟨ctl.read e _ _ (Or.inl fit),?_,?_⟩
  · rw [ctl.memory.writeable]
    exact e.writable _ _ (Or.inl fit)
  · intro i hi j hj
    exact no_remove_alias e srv (offset_in e.geometry.stateValid fit hi) hj

theorem removeCore (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (pc : s.pc = d.actualEntry)
    (arg : reg s 0 = listPtr (buffers a) (streamKey a))
    (index : reg s 1 = nestedOffset (buffers a)) (cap : (R.capacity s).toNat = 6) :
    R.CallEntry d.actualEntry s := by
  have head := list_head e.geometry (tableFit a)
  change s.readReg64 (.gpr 0) = _ at arg
  change s.readReg64 (.gpr 1) = _ at index
  refine ⟨remove_code e srv ctl, ctl.live, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arg]
    exact ctl.read e _ _ (Or.inl head)
  · rw [index]
    exact read_at_frame ctl e 32 (by decide)
  · rw [index, nestedOffset, BitVec.add_assoc]
    exact read_at_frame ctl e 40 (by decide)
  · rw [arg, ctl.memory.writeable]
    exact e.writable _ _ (Or.inl head)
  · rw [arg]
    intro j hj
    exact no_remove_alias e srv ⟨head.1,head.2⟩ hj
  · rw [arg,cap]
    exact removeEndpoints e srv ctl
  · exact Or.inr cap

end Quic.StreamAdvance.ARM64
