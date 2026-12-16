import Proofs.QuicRefLostRISCV64Store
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

open Sail.ConcurrencyInterfaceV1.PreSail

theorem one_or {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off lhs _ leftKnown left
  have r2 := stage_reads load.actualEntry off rhs _ rightKnown right
  simp only [execute_RTYPE, run_bind, r1, r2, run_pure]
  erw [xregWrite _ dst writes _]
  rfl

def connFlagTrace (p : Buffers) (v : Address) : List Event :=
  [event p 234 [(.read,v,8)],event p 238,event p 242 [(.write,v,8)]]

theorem connFlag (e : Loaded l a) (h : Control a s)
    (scratch : Scratch s) (prior : View (buffers a) (arena a s) (arena a a.initial))
    {b mask : Address} {d : Nat} (f : Field (buffers a) (b + 72) d)
    (here : s.regs.get? .PC = some (address (buffers a).entry 234))
    (pointer : HasWord s 18 b) (bits : HasWord s 6 mask) :
    ∃ t, Steps (buffers a).entry (connFlagTrace (buffers a) (b + 72)) s t ∧
      Control a t ∧ Scratch t ∧ t.regs.get? .PC = some (address (buffers a).entry 246) ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial) d
        (readWord (arena a a.initial) d ||| mask)) := by
  let p := buffers a
  let old := readWord (arena a a.initial) d
  have read := prior_word prior e f
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 234 := ⟨by rw [← base]; exact here,h.fixed⟩
  have scope : canRead p (b + 72) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have grant : canWrite p (b + 72) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 18) (dst := 14) e pc (by decide) (by decide) (by decide)
    b pointer 72 rfl (b + 72) rfl scope
  dsimp only at rd
  rw [read] at rd
  let u := regStep l.actualEntry 234 s 14 old
  have merged := one_or (s := u) (off := 238) (lhs := 14) (rhs := 6) (dst := 14) e rd.2
    (by decide) (by decide) (by decide) (by decide) old mask (word_set (by decide) _)
    (regStep_keeps bits (by decide) (by decide) (by decide)) rfl
  let v := regStep l.actualEntry 238 u 14 (old ||| mask)
  have keep {r : Nat} {w : Address} (arg : HasWord s r w) (ne : xreg r ≠ xreg 14) :
      HasWord v r w :=
    regStep_keeps (regStep_keeps arg ne (by unfold xreg; split <;> decide)
      (by unfold xreg; split <;> decide)) ne (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)
  have save := one_store8 (s := v) (off := 242) (base := 18) (src := 14) e merged.2
    (by decide) (by decide) (by decide) b (old ||| mask) (b + 72)
    (keep pointer (by decide)) (word_set (by decide) _) 72 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 242 v (a.physical (b + 72)) 8 ((old ||| mask).setWidth 64)
  have mem : bytes a t = written (bytes a s) (b + 72) (old ||| mask) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := h.store (t := t) e prior f _ mem
    (store_keeps (keep h.sp (by decide)) (by decide) (by decide)) save.2.frame
  have initial : s.regs.get? .x18 = some b := pointer
  have final : v.regs.get? .x18 = some b := keep pointer (by decide)
  have path := rd.1.append (merged.1.append save.1)
  refine ⟨t,?_,done.1,scratch.regStep.regStep.storeStep,by rw [buffer_entry e]; exact save.2.pc,done.2⟩
  simpa only [connFlagTrace,event,buffer_entry e,observe,reg,initial,final,List.cons_append,
    List.nil_append,Option.getD_some] using path

end Quic.RefLost.RISCV64
