import Proofs.QuicStreamAdvanceARM64Endpoints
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

def admitted (os : OS) (d : Load os.profile) (s : State) : Prop :=
  ∃ h : os.profile = Quic.RangesRemove.ARM64.OS.profile (removeOS os),
    R.LoadedEntry (removeOS os) (h ▸ d) s

theorem admit (e : Loaded l a) (srv : Services a d)
    (core : R.CallEntry d.actualEntry s)
    (ctl : Control a s)
    (arg : s.readReg64 (.gpr 0) = listPtr (buffers a) (streamKey a))
    (req : s.readReg64 (.gpr 1) = nestedOffset (buffers a))
    (ret : s.readReg64 (.gpr 30) = Remove.returnPC d)
    (cap : (R.capacity s).toNat = 6) :
    admitted os d s := by
  have g := e.geometry
  have aligned := list_aligned g (tableFit a) a.input.queue.slot.aligned
  have sep := remove_separate e
  have reqValid : (Region.mk (nestedOffset (buffers a)) 16).Valid :=
    Nat.le_trans (request_fit e).2 g.stackValid
  have reqAlign := request_aligned e
  have linked := removeLink e srv ctl
  have extent := list_valid g (tableFit a)
  have sp : s.sp.toNat % 16 = 0 := by rw [ctl.sp]; exact frame_mod g e.stackAligned
  rw [← arg] at aligned
  rw [← req] at reqValid reqAlign
  unfold listBlock at linked extent sep
  rw [← arg] at linked extent sep
  rw [← req] at sep
  have size : Quic.RangesRemove.listSize (R.capacity s).toNat = 104 := by rw [cap];rfl
  rw [← size] at linked extent sep
  cases os <;> exact ⟨rfl,core,linked,ret,extent,reqValid,sep,aligned,reqAlign,sp⟩

end Quic.StreamAdvance.ARM64
