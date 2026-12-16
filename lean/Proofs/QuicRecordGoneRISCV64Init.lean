import Proofs.QuicRecordGoneRISCV64Cursor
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


theorem record_byte (e : Loaded l a) (i : Nat) (fit : i < 128) :
    let addr := recordPtr a + BitVec.ofNat 64 i
    canRead (buffers a) addr 1 ∧
      mappedBytes (mapping a s) addr 1 = (arena a s ((req a).record + i)).toBitVec := by
  let p := buffers a
  have bound : (req a).record+128 ≤ p.extent := a.input.valid.2.2.2.2.2.2.2.1.2
  have off : (req a).record + i+1 ≤ p.extent := by omega
  have eq : recordPtr a + BitVec.ofNat 64 i = p.state + BitVec.ofNat 64 ((req a).record + i) := by
    have recNat : (record a).toNat = (req a).record := record_nat _ _
    rw [← recNat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,← BitVec.add_assoc];rfl
  let v := recordPtr a + BitVec.ofNat 64 i
  have pos : v.toNat = p.state.toNat + ((req a).record + i) := by
    unfold v;rw [eq];exact offset_nat e.geometry.stateValid off (by decide : 0 < 1)
  refine ⟨⟨by decide,Nat.mod_one _,.inl ?_⟩,?_⟩
  · rw [eq];exact inside_offset e.geometry.stateValid off (by decide : 0 < 1)
  · change mappedBytes (mapping a s) v 1 = (bytes a s (p.state.toNat + ((req a).record + i))).toBitVec
    rw [← pos]
    unfold bytes mappedBytesView
    rw [if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl

def initTrace (p : Buffers) (r : Address) : List Event :=
  [event p 152 [(.read,r+20,1)],event p 156]

theorem init_run (e : Loaded l a) (h : Accounted a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a) (recordPtr a)) s t ∧ Cursor a t 0 160 ∧
      View (buffers a) (arena a t) (account (arena a a.initial) (req a)) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 152 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  obtain ⟨grant,byte⟩ := record_byte (s := s) e 20 (by decide)
  have rd := one_load_u1 (src := 18) (dst := 22) e pc (by decide) (by decide) (by decide)
    (recordPtr a) h.recPtr 20 rfl (recordPtr a+20) rfl grant
  have val : (mappedBytes (mapping a s) (recordPtr a+20) 1).setWidth 64 = left a 0 := by
    have bound : (req a).record+128 ≤ p.extent := a.input.valid.2.2.2.2.2.2.2.1.2
    change mappedBytes (mapping a s) (recordPtr a+20) 1 =
      (arena a s ((req a).record+20)).toBitVec at byte
    rw [byte,h.view _ (by change (req a).record+20 < p.extent;omega)]
    have count : (account (arena a a.initial) (req a) ((req a).record+20)).toNat =
        (frames a).length := byte_frames a.input.valid
    rw [left,Nat.sub_zero,← count]
    generalize account (arena a a.initial) (req a) ((req a).record+20) = x
    change x.toBitVec.setWidth 64 = BitVec.ofNat 64 x.toBitVec.toNat
    rw [BitVec.ofNat_toNat]
  dsimp only at rd
  rw [val] at rd
  let u := regStep l.actualEntry 152 s 22 (left a 0)
  have cu : At (a := a) l u 156 := rd.2
  have recU : HasWord u 18 (recordPtr a) := regStep_keeps h.recPtr (by decide) (by decide) (by decide)
  have form := one_addi (src := 18) (dst := 23) e cu (by decide) (by decide) (by decide)
    (recordPtr a) recU 24 rfl
  rw [show sign_extend (m := 64) (24 : BitVec 12) = 24 from rfl,ptr_init] at form
  let t := regStep l.actualEntry 156 u 23 (framePtr a 0)
  have x : s.regs.get? .x18 = some (recordPtr a) := h.recPtr
  have old : HasWord u 22 (left a 0) := word_set (by decide) _
  refine ⟨t,?_,⟨⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),form.2.frame,h.saved,h.writes⟩,
    by unfold AtSite;rw [buffer_entry e];exact form.2.pc,
    regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep,word_set (by decide) _,
    regStep_keeps old (by decide) (by decide) (by decide)⟩,h.view⟩
  simpa only [initTrace,event,buffer_entry e,observe,reg,x,Option.getD_some,List.cons_append,List.nil_append]
    using rd.1.append form.1

end Quic.RecordGone.RISCV64