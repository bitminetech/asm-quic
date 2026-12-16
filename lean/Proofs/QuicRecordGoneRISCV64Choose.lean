import Proofs.QuicRecordGoneRISCV64Prep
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


def chooseTrace (p : Buffers) : List Event :=
  [event p 164,event p 168 [(.write,frame p+112,8)],event p 170,event p 172,event p 174]

theorem Cursor.savedWord {i off next : Nat} (h : Cursor a s i off) (e : Loaded l a)
    {v dest : Address} (pos : At (a := a) l (storeStep l.actualEntry off s dest 8 (v.setWidth 64)) next)
    {j : Nat} (fit : j+8 ≤ 32)
    (mem : bytes a (storeStep l.actualEntry off s dest 8 (v.setWidth 64)) =
      putLocal (buffers a) (bytes a s) j v) :
    let t := storeStep l.actualEntry off s dest 8 (v.setWidth 64)
    Cursor a t i next ∧ View (buffers a) (arena a t) (arena a s) ∧
      getLocal (buffers a) (bytes a t) j = v := by
  let t := storeStep l.actualEntry off s dest 8 (v.setWidth 64)
  obtain ⟨c,view,rd⟩ := Control.localStore (t := t) (m := arena a s) e h.toControl
    (fun _ _ => rfl) j fit v mem (store_keeps h.sp (by decide) (by decide)) pos.frame
  exact ⟨⟨c,by unfold AtSite;rw [buffer_entry e];exact pos.pc,
    store_keeps h.base (by decide) (by decide),store_keeps h.recPtr (by decide) (by decide),store_keeps h.connPtr (by decide) (by decide),
    store_keeps h.ack (by decide) (by decide),h.scratch.storeStep,store_keeps h.cursor (by decide) (by decide),store_keeps h.remaining (by decide) (by decide)⟩,view,rd⟩

theorem dispatch (e : Loaded l a) {i : Nat} (hy : Prepared a s i 174) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 174] s t ∧
      Prepared a t i (decision a) ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have cy : At (a := a) l s 174 := ⟨by rw [← base];exact hy.pc,hy.fixed⟩
  have br := one_branch (lhs := 19) (rhs := 0) (target := 184) e cy (by decide)
    .eq 10 (acked a) 0 (by decide) (by decide) hy.ack rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (acked a) 0 =
      (!(req a).acknowledged) := ack_test a
  rw [test] at br
  unfold decision
  cases mode : (req a).acknowledged
  · simp only [mode,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at br ⊢
    have tail : Steps p.entry [event p 174] s (jumpStep l.actualEntry 174 s (address l.actualEntry 184)) := by unfold event;rw [base];exact br.1
    refine ⟨_,tail,⟨⟨⟨jump_keeps hy.sp (by decide) (by decide),br.2.frame,hy.saved,hy.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
      jump_keeps hy.base (by decide) (by decide),jump_keeps hy.recPtr (by decide) (by decide),jump_keeps hy.connPtr (by decide) (by decide),
      jump_keeps hy.ack (by decide) (by decide),hy.scratch.jumpStep,jump_keeps hy.cursor (by decide) (by decide),jump_keeps hy.remaining (by decide) (by decide)⟩,
      jump_keeps hy.stateArg (by decide) (by decide),
      jump_keeps hy.requestArg (by decide) (by decide),hy.first⟩,fun _ _ => rfl⟩
  · simp only [mode,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at br ⊢
    have tail : Steps p.entry [event p 174] s (skipStep l.actualEntry 174 s) := by unfold event;rw [base];exact br.1
    refine ⟨_,tail,⟨⟨⟨skip_keeps hy.sp (by decide) (by decide),br.2.frame,hy.saved,hy.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
      skip_keeps hy.base (by decide) (by decide),skip_keeps hy.recPtr (by decide) (by decide),skip_keeps hy.connPtr (by decide) (by decide),
      skip_keeps hy.ack (by decide) (by decide),hy.scratch.skipStep,skip_keeps hy.cursor (by decide) (by decide),skip_keeps hy.remaining (by decide) (by decide)⟩,
      skip_keeps hy.stateArg (by decide) (by decide),
      skip_keeps hy.requestArg (by decide) (by decide),hy.first⟩,fun _ _ => rfl⟩

theorem choose_run (e : Loaded l a) {i : Nat} (h : Cursor a s i 164) :
    ∃ t, Steps (buffers a).entry (chooseTrace (buffers a)) s t ∧
      Prepared a t i (decision a) ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 164 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have sub := one_sub (lhs := 23) (rhs := 25) (dst := 5) e pc
    (by decide) (by decide) (by decide) (by decide) (framePtr a i) (buffers a).state
    h.cursor h.base rfl
  dsimp only at sub
  rw [cursorWord] at sub
  let u := regStep l.actualEntry 164 s 5 (offsetWord a i)
  have cu : At (a := a) l u 168 := sub.2
  have hu := h.writeReg e (by decide) cu
  have grant : canWrite p (localWord p 0) 8 := by
    rw [← local_arg]
    exact ⟨by decide,e.geometry.arg_align e.stackAligned,.inr e.geometry.arg_word⟩
  have store := one_store8 (base := 2) (src := 5) e cu (by decide) (by decide) (by decide)
    (frame p) (offsetWord a i) (localWord p 0) hu.sp (word_set (by decide) _) 112 rfl rfl grant grant.2.1
  let v := storeStep l.actualEntry 168 u (a.physical (localWord p 0)) 8 ((offsetWord a i).setWidth 64)
  have cv : At (a := a) l v 170 := store.2
  have mem : bytes a v = putLocal p (bytes a u) 0 (offsetWord a i) :=
    storeBytes (s := u) (v := localWord p 0) e (stackFit e.geometry (d := 112) (by decide)).2.2
      grant 168 (offsetWord a i) rfl
  obtain ⟨hv,view,rd⟩ := hu.savedWord (v := offsetWord a i) e cv (j := 0) (by decide) mem
  have move := move_reg (src := 25) (dst := 10) e cv (by decide) (by decide) (by decide)
    p.state hv.base rfl
  let w := regStep l.actualEntry 170 v 10 p.state
  have cw : At (a := a) l w 172 := move.2
  have hw := hv.writeReg e (by decide) cw
  have arg := one_addi (src := 2) (dst := 11) e cw (by decide) (by decide) (by decide)
    (frame p) hw.sp 112 rfl
  let y := regStep l.actualEntry 172 w 11 (frame p + 112)
  have cy : At (a := a) l y 174 := arg.2
  have hy := hw.writeReg e (by decide) cy
  have stateArg : HasWord w 10 p.state := word_set (by decide) _
  have reqArg : HasWord y 11 (p.arg .linuxRV) := word_set (by decide) _
  have lead : Steps p.entry [event p 164,event p 168 [(.write,frame p+112,8)],event p 170,event p 172] s y := by
    have x : u.regs.get? .x2 = some (frame p) := hu.sp
    unfold event
    rw [base]
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append]
      using sub.1.append (store.1.append (move.1.append arg.1))
  have prepared : Prepared a y i 174 :=
    ⟨hy,regStep_keeps stateArg (by decide) (by decide) (by decide),reqArg,rd⟩
  obtain ⟨t,tail,done,vt⟩ := dispatch e prepared
  exact ⟨t,lead.append tail,done,vt.trans view⟩

end Quic.RecordGone.RISCV64