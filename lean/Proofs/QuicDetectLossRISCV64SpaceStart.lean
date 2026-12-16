import Proofs.QuicDetectLossRISCV64PN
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def spaceSetup (p : Buffers) : List Event :=
  [event p 44,event p 46 [(.write,frame p+128,8)],event p 48,event p 50]

theorem space_start (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : Selected a s 44) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := by rw [show (space a).toNat = _ from a.input.space_nat]; exact Nat.lt_succ_of_le valid
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 44 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  let v := regStep l.actualEntry 44 s 11 (space a)
  have move := move_reg (src := 18) (dst := 11) e pc (by decide) (by decide) (by decide)
    (space a) h.index rfl
  have cv : At (a := a) l v 46 := move.2
  have sp : HasWord v 2 (frame p) := regStep_keeps (h.sp) (by decide) (by decide) (by decide)
  have grant : canWrite p (localWord p 0) 8 := by
    rw [← local_arg]
    exact ⟨by decide,e.geometry.arg_align e.stackAligned,.inr e.geometry.arg_word⟩
  have store := one_store8 (base := 2) (src := 11) e cv (by decide) (by decide) (by decide)
    (frame p) (space a) (localWord p 0) sp (word_set (by decide) _) 128 rfl rfl grant grant.2.1
  let w := storeStep l.actualEntry 46 v (a.physical (localWord p 0)) 8 ((space a).setWidth 64)
  have cw : At (a := a) l w 48 := store.2
  have mem : bytes a w = putLocal p (bytes a s) 0 (space a) :=
    storeBytes (s := v) (v := localWord p 0) e (stackFit e.geometry (d := 128) (by decide)).2.2
      grant 46 (space a) rfl
  obtain ⟨hw,vw,rd⟩ := Control.localStore (t := w) e h.toControl h.view 0 (by decide)
    (space a) mem (store_keeps sp (by decide) (by decide)) cw.frame
  let y := regStep l.actualEntry 48 w 10 (frame p + 128)
  have arg := one_addi (src := 2) (dst := 10) e cw (by decide) (by decide) (by decide)
    (frame p) hw.sp 128 rfl
  have cy : At (a := a) l y 50 := arg.2
  let t := regStep l.actualEntry 50 y 11 (frame p + 136)
  have out := one_addi (src := 2) (dst := 11) e cy (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps hw.sp (by decide) (by decide) (by decide)) 136 rfl
  have c : Control a t := ⟨regStep_keeps (regStep_keeps (hw.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),out.2.frame,hw.saved,hw.writes⟩
  have pct : AtSite a t (callOffset .space) := by unfold AtSite;rw [buffer_entry e];exact out.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e c .space pct
    h.scratch.regStep.storeStep.regStep.regStep
  have run : Steps p.entry (spaceSetup p) s t := by
    have x : v.regs.get? .x2 = some (frame p) := sp
    unfold spaceSetup event
    rw [base]
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using
      move.1.append (store.1.append (arg.1.append out.1))
  have ptr : HasWord y 10 (frame p+128) := word_set (by decide) _
  have same : bytes a (launch p .space t) = bytes a w := bytes_mem_congr rfl
  refine ⟨_,run.append call,entered,
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),?_,bound,?_,?_⟩
  · rw [local_output]
    exact launch_word p .space (word_set (by decide) _) (by decide) (by decide) (by decide)
  · rw [same];exact rd
  · unfold arena;rw [same];exact vw

end Quic.DetectLoss.Machine.RISCV64
