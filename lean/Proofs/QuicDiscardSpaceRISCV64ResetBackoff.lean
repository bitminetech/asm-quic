import Proofs.QuicDiscardSpaceRISCV64Reset
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 480000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem reset8 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 138 m) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 138,event (buffers a) 142 [(.write,connection a + 2296,8)]] s t ∧
      ResetAt a t 146 (DropSpaceRecords.writeWord m ((req a).connection + 2296) 0) := by
  let p := buffers a
  have field : Field p (connection a + 2296) ((req a).connection + 2296) := pto_field a
  have base := buffer_entry e
  have here : At (a := a) l s 138 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have set := one_addi (src := 9) (dst := 31) e here (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2047 rfl
  let u := regStep l.actualEntry 138 s 31 (connection a + 2047)
  have cu : At (a := a) l u 142 := set.2
  have ptr : HasWord u 31 (connection a + 2047) := word_set (by decide) _
  have scope : canWrite p (connection a + 2296) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 31) (src := 0) e cu (by decide) (by decide) (by decide)
    (connection a + 2047) 0 (connection a + 2296) ptr rfl 249 rfl (by rw [BitVec.add_assoc]; rfl) scope scope.2.1
  let t := storeStep l.actualEntry 142 u (a.physical (connection a + 2296)) 8 (0 : Address)
  have atEnd : At (a := a) l t 146 := run.2
  have mem : bytes a t = written (bytes a s) (connection a + 2296) 0 :=
    storeBytes (s := u) (v := connection a + 2296) e (field.valid e.geometry) scope 142 0 rfl
  have sp : HasWord t 2 (frame p) := store_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem sp atEnd.frame
  rw [word_bytes] at view
  refine ⟨t,?_,c,?_,store_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),store_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    TimerRegs.stored (h.timerRegs.set (by decide) (by decide)),
    (by intro no; omega),view⟩
  · have loc : u.regs.get? .x31 = some (connection a + 2047) := ptr
    unfold event
    rw [show (buffers a).entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append,BitVec.add_assoc,show (2047#64 + 249 = 2296) by decide] using set.1.append run.1
  · unfold AtSite
    rw [base]
    exact atEnd.pc

end Quic.DiscardSpace.Machine.RISCV64
