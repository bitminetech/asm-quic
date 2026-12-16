import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCGate
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

def ccStageTrace (p : Buffers) : List Event := [event p 452 [(.write,frame p+112,8)]]

theorem cc_stage (e : Loaded l a) (h : CCFrame a s 452) :
    ∃ t, Steps (buffers a).entry (ccStageTrace (buffers a)) s t ∧
      CCFrame a t 454 ∧ getWork (buffers a) (bytes a t) 0 = lossWord a.input.x := by
  let p := buffers a
  let val := lossWord a.input.x
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have pc : At (a := a) l s 452 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant := (stackScope e 112 (by decide) (by decide)).2
  have wr := one_store8 (base := 2) (src := 24) e pc (by decide) (by decide) (by decide)
    (frame p) val (slot p 112) h.sp h.latest 112 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 452 s (a.physical (slot p 112)) 8 (val.setWidth 64)
  have ct' : At (a := a) l t 454 := wr.2
  have mem : bytes a t = putWork p (bytes a s) 0 val :=
    storeBytes (s := s) (v := slot p 112) e (stackFit e.geometry (d := 112) (by decide)).2.2 grant 452 val rfl
  obtain ⟨ct,view,rd⟩ := Control.workStore (t := t) e h.toControl same 0 (by decide)
    val mem (store_keeps h.sp (by decide) (by decide)) ct'.frame
  have keep := work_keep e.geometry (bytes a s) 0 176 (by decide) (by decide) (by decide) val
  rw [← mem] at keep
  refine ⟨t,?_,⟨ct,by unfold AtSite;rw [buffer_entry e];exact ct'.pc,h.progress.reframe view,
    store_keeps h.base (by decide) (by decide),store_keeps h.connPtr (by decide) (by decide),
    h.scratch.storeStep,store_keeps h.latest (by decide) (by decide),keep.trans h.span⟩,rd⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  unfold ccStageTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,Option.getD_some] using wr.1

end Quic.DetectLoss.Machine.RISCV64
