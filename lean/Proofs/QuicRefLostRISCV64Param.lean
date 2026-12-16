import Proofs.QuicRefLostRISCV64Offset
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




structure Params (a : Invocation) (s : RAMMachine) : Prop extends Live a s where
  pc : AtSite a s 210
  startValue : HasWord s 11 (packet a).first
  stopValue : HasWord s 12 (packet a).stop
  finValue : HasWord s 13 (packet a).fin

def paramTrace (p : Buffers) (ref : Address) : List Event :=
  [event p 198 [(.read,ref+14,2)], event p 202, event p 204 [(.read,ref+1,1)], event p 208]

theorem param_run (e : Loaded l a) (h : OffsetReady a s) :
    ∃ t, Steps (buffers a).entry (paramTrace (buffers a) (frameRef a)) s t ∧ Params a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 198 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have al : (frameRef a+14).toNat % 2 = 0 := by
    have st := e.geometry.aligned.1
    have ptr : (input a).toNat % 8 = 0 := a.input.layout.refAligned
    change (frameRef a + 14#64).toNat % 2 = 0
    rw [BitVec.toNat_add,ref_nat e,BitVec.toNat_ofNat];omega
  have rd := one_load_u2 (src := 8) (dst := 12) e c (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 14 rfl (frameRef a + 14) rfl
    ⟨by decide,al,.inl (ref_scope e 14 2 (by decide) (by decide))⟩
  dsimp only at rd
  rw [h.toLive.length e] at rd
  let u := regStep l.actualEntry 198 s 12 (dataLength a)
  have cu : At (a := a) l u 202 := rd.2
  have hu : Live a u := h.toLive.changed (by decide) cu.frame
  have st0 : HasWord u 11 (packet a).first :=
    regStep_keeps h.startValue (by decide) (by decide) (by decide)
  have sum := one_add (lhs := 12) (rhs := 11) (dst := 12) e cu
    (by decide) (by decide) (by decide) (by decide) (dataLength a) (packet a).first
    (word_set (by decide) _) st0 rfl
  dsimp only at sum
  rw [BitVec.add_comm (dataLength a),← packet_stop] at sum
  let w := regStep l.actualEntry 202 u 12 (packet a).stop
  have cw : At (a := a) l w 204 := sum.2
  have hw : Live a w := hu.changed (by decide) cw.frame
  have byte := one_load_u1 (src := 8) (dst := 13) e cw (by decide) (by decide) (by decide)
    (frameRef a) hw.refPtr 1 rfl (frameRef a + 1) rfl
    ⟨by decide,Nat.mod_one _,.inl (ref_scope e 1 1 (by decide) (by decide))⟩
  dsimp only at byte
  rw [hw.fin e] at byte
  let v := regStep l.actualEntry 204 w 13 ((rawFin a).toBitVec.setWidth 64)
  have cv : At (a := a) l v 208 := byte.2
  have hv : Live a v := hw.changed (by decide) cv.frame
  have mask := one_andi (src := 13) (dst := 13) e cv (by decide) (by decide) (by decide)
    ((rawFin a).toBitVec.setWidth 64) (word_set (by decide) _) 1 rfl
  let t := regStep l.actualEntry 208 v 13 ((rawFin a).toBitVec.setWidth 64 &&& 1)
  have ct : At (a := a) l t 210 := mask.2
  have st : HasWord w 11 (packet a).first :=
    regStep_keeps st0 (by decide) (by decide) (by decide)
  have len : HasWord w 12 (packet a).stop := word_set (by decide) _
  refine ⟨t,?_,hv.changed (by decide) ct.frame,?_,
    regStep_keeps (regStep_keeps st (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps len (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),?_⟩
  · have x8 : s.regs.get? .x8 = some (frameRef a) := h.refPtr
    have y8 : w.regs.get? .x8 = some (frameRef a) := hw.refPtr
    have path := rd.1.append (sum.1.append (byte.1.append mask.1))
    unfold paramTrace event
    rw [buffer_entry e]
    simpa only [observe,reg,x8,y8,Option.getD_some,List.cons_append,List.nil_append] using path
  · unfold AtSite
    rw [buffer_entry e];exact ct.pc
  · rw [← packed_fin]
    exact word_set (by decide) _

end Quic.RefLost.RISCV64
