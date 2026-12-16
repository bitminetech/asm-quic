import Proofs.QuicRefLostRISCV64Reader
import Proofs.QuicRefLostRISCV64Exit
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



def retireTrace (p : Buffers) (ref conn : Address) : List Event :=
  [event p 138 [(.read,ref + 4,4)], event p 142 [(.write,conn + 224,8)]]

theorem retire_store (e : Loaded l a) (h : Testing a s 138) :
    let p := buffers a
    ∃ t, Steps p.entry (retireTrace p (frameRef a) (connection a)) s t ∧
      Control a t ∧ Scratch t ∧ t.regs.get? .PC = some (address p.entry 146) ∧
      View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).conn.toNat+224) (retireIndex a)) := by
  let p := buffers a
  have f : Field p (connection a + 224) ((req a).conn.toNat+224) :=
    a.input.field 224 (by decide) (by decide)
  have read := retire_read e h.toGate
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 138 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (frameRef a + 4) 4 := by
    refine ⟨by decide,?_,.inl (ref_scope e 4 4 (by decide) (by decide))⟩
    have align := e.geometry.aligned.1
    have off : (input a).toNat % 8 = 0 := a.input.layout.refAligned
    rw [BitVec.toNat_add,ref_nat e]
    change (_ + 4) % (2^64) % 4 = 0
    omega
  have grant : canWrite p (connection a + 224) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load_u4 (src := 8) (dst := 6) e pc (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 4 rfl (frameRef a + 4) rfl scope
  dsimp only at rd
  rw [read] at rd
  let u := regStep l.actualEntry 138 s 6 (retireIndex a)
  have conn : HasWord u 18 (connection a) :=
    regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have save := one_store8 (s := u) (off := 142) (base := 18) (src := 6) e rd.2
    (by decide) (by decide) (by decide) (connection a) (retireIndex a) (connection a + 224)
    conn (word_set (by decide) _) 224 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 142 u (a.physical (connection a + 224)) 8 ((retireIndex a).setWidth 64)
  have mem : bytes a t = written (bytes a s) (connection a + 224) (retireIndex a) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := h.toControl.store (t := t) e (h.view e) f _ mem
    (store_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide)) (by decide) (by decide))
    save.2.frame
  have initial : s.regs.get? .x8 = some (frameRef a) := h.refPtr
  have final : u.regs.get? .x18 = some (connection a) := conn
  refine ⟨t,?_,done.1,h.scratch.regStep.storeStep,by rw [buffer_entry e]; exact save.2.pc,done.2⟩
  simpa only [retireTrace,event,buffer_entry e,observe,reg,initial,final,List.cons_append,
    List.nil_append,Option.getD_some] using rd.1.append save.1

end Quic.RefLost.RISCV64
