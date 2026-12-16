import Proofs.QuicRefLostRISCV64Notify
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



open Quic.RangesAdd (readWord)

def streamFlagTrace (p : Buffers) (v : Address) : List Event :=
  [event p 224 [(.read,v,8)],event p 226,event p 230 [(.write,v,8)]]

theorem streamFlag (e : Loaded l a) (h : Control a s)
    (scratch : Scratch s) (prior : View (buffers a) (arena a s) (arena a a.initial))
    {b mask : Address} {d : Nat} (f : Field (buffers a) (b + 48) d)
    (here : s.regs.get? .PC = some (address (buffers a).entry 224))
    (pointer : HasWord s 10 b) (bits : HasWord s 19 mask) :
    ∃ t, Steps (buffers a).entry (streamFlagTrace (buffers a) (b + 48)) s t ∧
      Control a t ∧ Scratch t ∧ t.regs.get? .PC = some (address (buffers a).entry 232) ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial) d
        (readWord (arena a a.initial) d ||| mask)) := by
  let p := buffers a
  let old := readWord (arena a a.initial) d
  have read := prior_word prior e f
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 224 := ⟨by rw [← base]; exact here,h.fixed⟩
  have scope : canRead p (b + 48) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have grant : canWrite p (b + 48) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 10) (dst := 14) e pc (by decide) (by decide) (by decide)
    b pointer 48 rfl (b + 48) rfl scope
  dsimp only at rd
  rw [read] at rd
  let u := regStep l.actualEntry 224 s 14 old
  have merged := one_or (s := u) (off := 226) (lhs := 14) (rhs := 19) (dst := 14) e rd.2
    (by decide) (by decide) (by decide) (by decide) old mask (word_set (by decide) _)
    (regStep_keeps bits (by decide) (by decide) (by decide)) rfl
  let v := regStep l.actualEntry 226 u 14 (old ||| mask)
  have keep {r : Nat} {w : Address} (arg : HasWord s r w) (ne : xreg r ≠ xreg 14) :
      HasWord v r w :=
    regStep_keeps (regStep_keeps arg ne (by unfold xreg; split <;> decide)
      (by unfold xreg; split <;> decide)) ne (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)
  have save := one_store8 (s := v) (off := 230) (base := 10) (src := 14) e merged.2
    (by decide) (by decide) (by decide) b (old ||| mask) (b + 48)
    (keep pointer (by decide)) (word_set (by decide) _) 48 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 230 v (a.physical (b + 48)) 8 ((old ||| mask).setWidth 64)
  have mem : bytes a t = written (bytes a s) (b + 48) (old ||| mask) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := h.store (t := t) e prior f _ mem
    (store_keeps (keep h.sp (by decide)) (by decide) (by decide)) save.2.frame
  have initial : s.regs.get? .x10 = some b := pointer
  have final : v.regs.get? .x10 = some b := keep pointer (by decide)
  have path := rd.1.append (merged.1.append save.1)
  refine ⟨t,?_,done.1,scratch.regStep.regStep.storeStep,by rw [buffer_entry e]; exact save.2.pc,done.2⟩
  simpa only [streamFlagTrace,event,buffer_entry e,observe,reg,initial,final,List.cons_append,
    List.nil_append,Option.getD_some] using path

end Quic.RefLost.RISCV64
