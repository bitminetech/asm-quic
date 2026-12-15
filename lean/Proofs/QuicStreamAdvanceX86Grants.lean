import Proofs.QuicStreamAdvanceX86Endpoints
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

def admitted (os : OS) (d : Load os.profile) (s : Cpu) : Prop :=
  ∃ h : os.profile = Quic.RangesRemove.X86_64.OS.profile (removeOS os),
    R.LoadedEntry (removeOS os) (h ▸ d) s

theorem admit (e : Loaded l a) (srv : Services a d)
    (core : R.CallEntry d.actualEntry s)
    (mem : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem)
    (stack : s.regs.rsp = frame (buffers a))
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (req : s.regs.rsi = nestedOffset (buffers a))
    (ret : Quic.RangesRemove.X86_64.returnAddress s = Remove.returnPC d)
    (cap : (R.capacity s).toNat = 6) :
    admitted os d s := by
  have g := e.geometry
  have aligned := list_aligned g (tableFit a) a.input.queue.slot.aligned
  have sep := remove_separate e
  have reqValid : (Region.mk (nestedOffset (buffers a)) 16).Valid :=
    Nat.le_trans (request_fit e).2 g.stackValid
  have reqAlign := request_aligned e
  have linked := removeLink e srv mem
  have extent := list_valid g (tableFit a)
  have sp : s.regs.rsp.toNat % 16 = 8 := by rw [stack]; exact frame_mod g e.stackAligned
  have stackValid : (Region.mk s.regs.rsp 8).Valid := by
    rw [stack]
    have sub := stack_inside g (off := 0) (width := 8) (by decide) (by decide)
    simpa [Region.Valid] using Nat.le_trans sub.2 g.stackValid
  rw [← arg] at aligned
  rw [← req] at reqValid reqAlign
  unfold listBlock at linked extent sep
  rw [← arg] at linked extent sep
  rw [← req] at sep
  have size : Quic.RangesRemove.listSize (R.capacity s).toNat = 104 := by rw [cap];rfl
  rw [← size] at linked extent sep
  cases os <;> exact ⟨rfl,core,linked,ret,extent,reqValid,sep,aligned,reqAlign,stackValid,sp⟩

end Quic.StreamAdvance.X86_64
