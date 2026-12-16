import Proofs.QuicRecordGoneRISCV64LossRead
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


def lossTrace (p : Buffers) (r : Address) : List Event :=
  [event p 184,event p 188 [(.write,p.arg .linuxRV + 8,8)],
   event p 190 [(.read,r+18,1)],event p 194 [(.write,p.arg .linuxRV + 16,8)]]

theorem loss_run (e : Loaded l a) {i : Nat} (h : Prepared a s i 184)
    (mode : (req a).acknowledged = false) (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    ∃ t, Steps (buffers a).entry (lossTrace (buffers a) (recordPtr a)) s t ∧
      LossArgs a t i ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 184 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have sub := one_sub (lhs := 9) (rhs := 25) (dst := 12) e pc
    (by decide) (by decide) (by decide) (by decide) (connection a) p.state
    h.connPtr h.base rfl
  dsimp only at sub
  rw [connOffset] at sub
  let u := regStep l.actualEntry 184 s 12 (conn a)
  have cu : At (a := a) l u 188 := sub.2
  have hu := h.toCursor.writeReg e (by decide) cu
  have arg : HasWord u 11 (p.arg .linuxRV) := regStep_keeps h.requestArg (by decide) (by decide) (by decide)
  have sta : HasWord u 10 p.state := regStep_keeps h.stateArg (by decide) (by decide) (by decide)
  have g : canWrite p (localWord p 8) 8 := (stackScope e 120 (by decide) (by decide)).2
  have st := one_store8 (base := 11) (src := 12) e cu (by decide) (by decide) (by decide)
    (p.arg .linuxRV) (conn a) (localWord p 8) arg (word_set (by decide) _) 8 rfl (slot8 p) g g.2.1
  let v := storeStep l.actualEntry 188 u (a.physical (localWord p 8)) 8 ((conn a).setWidth 64)
  have cv : At (a := a) l v 190 := st.2
  have mem : bytes a v = putLocal p (bytes a u) 8 (conn a) :=
    storeBytes (s := u) (v := localWord p 8) e (stackFit e.geometry (d := 120) (by decide)).2.2
      g 188 (conn a) rfl
  obtain ⟨hv,vv,second⟩ := hu.savedWord (v := conn a) e cv (j := 8) (by decide) mem
  have rd := one_load_u1 (src := 18) (dst := 12) e cv (by decide) (by decide) (by decide)
    (recordPtr a) hv.recPtr 18 rfl (recordPtr a+18) rfl (record_byte e 18 (by decide) (s := v)).1
  dsimp only at rd
  rw [loss_byte e mode res (fresh_view vv prev)] at rd
  let w := regStep l.actualEntry 190 v 12 (pn a)
  have cw : At (a := a) l w 194 := rd.2
  have hw := hv.writeReg e (by decide) cw
  have arg' : HasWord w 11 (p.arg .linuxRV) :=
    regStep_keeps (store_keeps arg (by decide) (by decide)) (by decide) (by decide) (by decide)
  have sta' : HasWord w 10 p.state :=
    regStep_keeps (store_keeps sta (by decide) (by decide)) (by decide) (by decide) (by decide)
  have g' : canWrite p (localWord p 16) 8 := (stackScope e 128 (by decide) (by decide)).2
  have st' := one_store8 (base := 11) (src := 12) e cw (by decide) (by decide) (by decide)
    (p.arg .linuxRV) (pn a) (localWord p 16) arg' (word_set (by decide) _) 16 rfl (slot16 p) g' g'.2.1
  let t := storeStep l.actualEntry 194 w (a.physical (localWord p 16)) 8 ((pn a).setWidth 64)
  have ct : At (a := a) l t 196 := st'.2
  have mem' : bytes a t = putLocal p (bytes a w) 16 (pn a) :=
    storeBytes (s := w) (v := localWord p 16) e (stackFit e.geometry (d := 128) (by decide)).2.2
      g' 194 (pn a) rfl
  obtain ⟨ht,vt,third⟩ := hw.savedWord (v := pn a) e ct (j := 16) (by decide) mem'
  refine ⟨t,?_,⟨⟨ht,store_keeps sta' (by decide) (by decide),
    store_keeps arg' (by decide) (by decide),?_⟩,?_,third⟩,vt.trans vv⟩
  · have xu : u.regs.get? .x11 = some (p.arg .linuxRV) := arg
    have xv : v.regs.get? .x18 = some (recordPtr a) := hv.recPtr
    have xw : w.regs.get? .x11 = some (p.arg .linuxRV) := arg'
    unfold lossTrace event
    rw [base]
    simpa only [observe,reg,xu,xv,xw,Option.getD_some,List.cons_append,List.nil_append]
      using sub.1.append (st.1.append (rd.1.append st'.1))
  · rw [mem',local_keep e.geometry _ 16 0 (by decide) (by decide) (by decide)]
    change getLocal p (bytes a v) 0 = _
    rw [mem,local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide)]
    exact h.first
  · rw [mem',local_keep e.geometry _ 16 8 (by decide) (by decide) (by decide)]
    exact second

end Quic.RecordGone.RISCV64