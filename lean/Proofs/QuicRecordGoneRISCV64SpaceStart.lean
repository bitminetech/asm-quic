import Proofs.QuicRecordGoneRISCV64PN
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def spaceSetup (p : Buffers) : List Event :=
  [event p 112,event p 116,event p 120 [(.write,frame p+112,8)],event p 122,event p 124]

theorem space_start (e : Loaded l a)
    (h : Ledger a s 112 (afterFlight (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 112 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 112 s 11 (packed a >>> (16 : Nat))
  have shift := one_srli (src := 20) (dst := 11) e pc (by decide) (by decide) (by decide)
    (packed a) h.detail 16 rfl
  have cu : At (a := a) l u 116 := shift.2
  let v := regStep l.actualEntry 116 u 11 (pn a)
  have mask := one_andi (src := 11) (dst := 11) e cu (by decide) (by decide) (by decide)
    (packed a >>> (16 : Nat)) (word_set (by decide) _) 255 rfl
  rw [show sign_extend (m := 64) (255 : BitVec 12) = 255 from rfl,index_bits] at mask
  have cv : At (a := a) l v 120 := mask.2
  have sp : HasWord v 2 (frame p) := regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have grant : canWrite p (localWord p 0) 8 := by
    rw [← local_arg]
    exact ⟨by decide,e.geometry.arg_align e.stackAligned,.inr e.geometry.arg_word⟩
  have store := one_store8 (base := 2) (src := 11) e cv (by decide) (by decide) (by decide)
    (frame p) (pn a) (localWord p 0) sp (word_set (by decide) _) 112 rfl rfl grant grant.2.1
  let w := storeStep l.actualEntry 120 v (a.physical (localWord p 0)) 8 ((pn a).setWidth 64)
  have cw : At (a := a) l w 122 := store.2
  have mem : bytes a w = putLocal p (bytes a s) 0 (pn a) :=
    storeBytes (s := v) (v := localWord p 0) e (stackFit e.geometry (d := 112) (by decide)).2.2
      grant 120 (pn a) rfl
  obtain ⟨hw,vw,rd⟩ := Control.localStore (t := w) e h.toControl h.view 0 (by decide)
    (pn a) mem (store_keeps sp (by decide) (by decide)) cw.frame
  let y := regStep l.actualEntry 122 w 10 (frame p + 112)
  have arg := one_addi (src := 2) (dst := 10) e cw (by decide) (by decide) (by decide)
    (frame p) hw.sp 112 rfl
  have cy : At (a := a) l y 124 := arg.2
  let t := regStep l.actualEntry 124 y 11 (frame p + 120)
  have out := one_addi (src := 2) (dst := 11) e cy (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps hw.sp (by decide) (by decide) (by decide)) 120 rfl
  have c : Control a t := ⟨regStep_keeps (regStep_keeps (hw.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),out.2.frame,hw.saved,hw.writes⟩
  have pct : AtSite a t (callOffset .space) := by unfold AtSite;rw [buffer_entry e];exact out.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e c .space pct
    h.scratch.regStep.regStep.storeStep.regStep.regStep
  have run : Steps p.entry (spaceSetup p) s t := by
    have x : v.regs.get? .x2 = some (frame p) := sp
    unfold spaceSetup event
    rw [base]
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using
      shift.1.append (mask.1.append (store.1.append (arg.1.append out.1)))
  have ptr : HasWord y 10 (frame p+112) := word_set (by decide) _
  have same : bytes a (launch p .space t) = bytes a w := bytes_mem_congr rfl
  refine ⟨_,run.append call,entered,
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (regStep_keeps (store_keeps (regStep_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .space (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),?_,?_,?_⟩
  · rw [local_output]
    exact launch_word p .space (word_set (by decide) _) (by decide) (by decide) (by decide)
  · rw [same];exact rd
  · unfold arena;rw [same];exact vw

end Quic.RecordGone.RISCV64