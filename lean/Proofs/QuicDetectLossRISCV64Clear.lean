import Proofs.QuicDetectLossRISCV64Timer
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

def clearTrace (p : Buffers) (ptr : Address) :=
  [event p 56 [(.read,frame p+136,8)],event p 58,event p 60,event p 62,event p 64 [(.write,ptr+56,8)]]

theorem clear_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (spacePtr a)) s t ∧ Reset a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 56 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (frame p + 136) 8 := by
    have hit : p.output .linuxRV = frame p + 136 := local_output p
    rw [← hit]
    exact ⟨by decide,e.geometry.output_align e.stackAligned,
      .inr (.inr (e.geometry.stack_read e.geometry.output_area))⟩
  have rd := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 136 rfl (frame p + 136) rfl scope
  have output : mappedBytes (mapping a s) (frame p + 136) 8 = spaceResult a :=
    (mappedWord (stackFit e.geometry (d := 136) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.result
  dsimp only at rd
  rw [output] at rd
  let u := regStep l.actualEntry 56 s 10 (spaceResult a)
  have cu : At (a := a) l u 58 := rd.2
  have form := one_add (lhs := 10) (rhs := 9) (dst := 10) e cu (by decide) (by decide)
    (by decide) (by decide) (spaceResult a) (connection a) (word_set (by decide) _)
    (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) rfl
  dsimp only at form
  rw [BitVec.add_comm (spaceResult a)] at form
  let v := regStep l.actualEntry 58 u 10 (spacePtr a)
  have cv : At (a := a) l v 60 := form.2
  have move := move_reg (src := 10) (dst := 19) e cv (by decide) (by decide) (by decide)
    (spacePtr a) (word_set (by decide) _) rfl
  let w := regStep l.actualEntry 60 v 19 (spacePtr a)
  have cw : At (a := a) l w 62 := move.2
  have li := one_addi (src := 0) (dst := 5) e cw (by decide) (by decide) (by decide) 0 rfl (-1) rfl
  let y := regStep l.actualEntry 62 w 5 (-1)
  have cy : At (a := a) l y 64 := li.2
  have ptr : HasWord y 19 (spacePtr a) :=
    regStep_keeps (word_set (by decide) _) (by decide) (by decide) (by decide)
  have f := timer_field a
  have grant : canWrite p (spacePtr a+56) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have save := one_store8 (base := 19) (src := 5) e cy (by decide) (by decide) (by decide)
    (spacePtr a) (-1) (spacePtr a+56) ptr (word_set (by decide) _) 56 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 64 y (a.physical (spacePtr a+56)) 8 ((-1 : Address).setWidth 64)
  have mem : bytes a t = written (bytes a s) (spacePtr a+56) (-1) :=
    storeBytes (s := y) e (f.valid e.geometry) grant 64 (-1) rfl
  have sp : HasWord t 2 (frame p) := store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have done := h.toControl.store (t := t) e h.view f _ mem sp save.2.frame
  refine ⟨t,?_,done.1,by rw [buffer_entry e];exact save.2.pc,
    store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep.storeStep,store_keeps ptr (by decide) (by decide),done.2⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  have z : y.regs.get? .x19 = some (spacePtr a) := ptr
  unfold clearTrace event
  rw [base]
  simpa only [observe,reg,x,z,Option.getD_some,List.cons_append,List.nil_append] using
    rd.1.append (form.1.append (move.1.append (li.1.append save.1)))

end Quic.DetectLoss.Machine.RISCV64
