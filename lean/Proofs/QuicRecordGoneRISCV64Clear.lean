import Proofs.QuicRecordGoneAccounting
import Proofs.QuicRecordGoneRISCV64Locate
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


structure Ledger (a : Invocation) (s : RAMMachine) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  base : HasWord s 25 ((buffers a).state)
  recPtr : HasWord s 18 (recordPtr a)
  connPtr : HasWord s 9 (connection a)
  ack : HasWord s 19 (acked a)
  scratch : Scratch s
  detail : HasWord s 20 (packed a)
  view : View (buffers a) (arena a s) m

theorem infoField (a : Invocation) : Field (buffers a) (recordPtr a + 16) ((req a).record+16) :=
  a.input.recordField 16 (by decide) (by decide)

def maskWord (a : Invocation) := packed a &&& 0xfffffffffeffffff#64

def clearTrace (p : Buffers) (recPtr : Address) : List Event :=
  [event p 44 [(.read,recPtr+16,8)],event p 48,event p 52,event p 54,
   event p 58 [(.write,recPtr+16,8)]]

theorem clear_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (recordPtr a)) s t ∧
      Ledger a t 62 (cleared (arena a a.initial) (req a)) := by
  let p := buffers a
  have f := infoField a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 44 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (recordPtr a + 16) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have grant : canWrite p (recordPtr a + 16) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 18) (dst := 20) e pc (by decide) (by decide) (by decide)
    (recordPtr a) h.recPtr 16 rfl (recordPtr a + 16) rfl scope
  dsimp only at rd
  rw [prior_word h.view e f] at rd
  let u := regStep l.actualEntry 44 s 20 (packed a)
  have pc48 : At (a := a) l u 48 := rd.2
  have high := one_reg (n := 5) e pc48 (by decide) (by decide) 0xffffffffff000000 (by
    change (execute_UTYPE 0xff000 (r 5) .LUI).run _ = _
    simp only [execute_UTYPE,run_bind,run_pure]
    erw [xregWrite _ 5 (by decide) _]
    rfl)
  let v := regStep l.actualEntry 48 u 5 0xffffffffff000000
  have pc52 : At (a := a) l v 52 := high.2
  have low := one_addi (src := 5) (dst := 5) e pc52 (by decide) (by decide) (by decide)
    0xffffffffff000000 (word_set (by decide) _) (-1) rfl
  let y := regStep l.actualEntry 52 v 5 0xfffffffffeffffff
  have pc54 : At (a := a) l y 54 := low.2
  have old : HasWord u 20 (packed a) := word_set (by decide) _
  have data : HasWord y 20 (packed a) := regStep_keeps (regStep_keeps (old) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have masked := one_reg (n := 5) e pc54 (by decide) (by decide) (maskWord a) (by
    change (execute_RTYPE (r 5) (r 20) (r 5) .AND).run _ = _
    have r1 := stage_reads l.actualEntry 54 20 _ (by decide) data
    have r2 := stage_reads (s := y) l.actualEntry 54 5 0xfffffffffeffffff (by decide)
      (word_set (by decide) _)
    simp only [execute_RTYPE,run_bind,run_pure]
    erw [r1]
    change (rX_bits (r 5)).run (stage l.actualEntry 54 y) = _ at r2
    simp only [r2]
    erw [xregWrite _ 5 (by decide) _]
    rfl)
  let z := regStep l.actualEntry 54 y 5 (maskWord a)
  have ptr : HasWord z 18 (recordPtr a) := regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have save := one_store8 (s := z) (off := 58) (base := 18) (src := 5) e masked.2
    (by decide) (by decide) (by decide) (recordPtr a) (maskWord a) (recordPtr a + 16)
    ptr (word_set (by decide) _) 16 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 58 z (a.physical (recordPtr a + 16)) 8 ((maskWord a).setWidth 64)
  have mem : bytes a t = written (bytes a s) (recordPtr a + 16) (maskWord a) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := h.toControl.store (t := t) e h.view f _ mem
    (store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) save.2.frame
  have initial : s.regs.get? .x18 = some (recordPtr a) := h.recPtr
  have final : z.regs.get? .x18 = some (recordPtr a) := ptr
  refine ⟨t,?_,done.1,by rw [buffer_entry e]; exact save.2.pc,
    store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),store_keeps (ptr) (by decide) (by decide),
    store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),store_keeps (regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep.storeStep,store_keeps (regStep_keeps (data) (by decide) (by decide) (by decide)) (by decide) (by decide),done.2⟩
  simpa only [clearTrace,event,buffer_entry e,observe,reg,initial,final,List.cons_append,
    List.nil_append,Option.getD_some] using
    rd.1.append (high.1.append (low.1.append (masked.1.append save.1)))

end Quic.RecordGone.RISCV64