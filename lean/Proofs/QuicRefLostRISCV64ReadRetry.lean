import Proofs.QuicRefLostRISCV64Discard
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




theorem Crypto.change5 {base : Address} {off : Nat} {w : Address} (h : Crypto a s)
    (fixed : CallFrame a (regStep base off s 5 w)) : Crypto a (regStep base off s 5 w) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),fixed,h.saved,h.writes⟩,
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),h.stack,h.scratch.regStep,
    regStep_keeps h.ptr (by decide) (by decide) (by decide)⟩

structure RetryReady (a : Invocation) (s : RAMMachine) : Prop extends Crypto a s where
  pc : AtSite a s 88
  startValue : HasWord s 5 (packet a).first

def retryRead (p : Buffers) (ref : Address) : List Event :=
  [event p 78 [(.read,ref+8,8)],event p 82,event p 84]

theorem retry_read (e : Loaded l a) (h : Crypto a s)
    (pc : AtSite a s 78) :
    ∃ t, Steps (buffers a).entry (retryRead (buffers a) (frameRef a)) s t ∧ RetryReady a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 78 := ⟨by rw [← base];exact pc,h.fixed⟩
  have al : (frameRef a+8).toNat % 8 = 0 := by
    have st := e.geometry.aligned.1
    have ptr : (input a).toNat % 8 = 0 := a.input.layout.refAligned
    change (frameRef a + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add,ref_nat e,BitVec.toNat_ofNat];omega
  have rd := one_load8 (src := 8) (dst := 5) e c (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 8 rfl (frameRef a + 8) rfl
    ⟨by decide,al,.inl (ref_scope e 8 8 (by decide) (by decide))⟩
  dsimp only at rd
  rw [h.start e] at rd
  let u := regStep l.actualEntry 78 s 5 (packedStart a)
  have cu : At (a := a) l u 82 := rd.2
  have hu : Crypto a u := h.change5 cu.frame
  have sh := one_slli (src := 5) (dst := 5) e cu (by decide) (by decide) (by decide)
    (packedStart a) (word_set (by decide) _) 16 rfl
  let v := regStep l.actualEntry 82 u 5 (packedStart a <<< (16 : Nat))
  have cv : At (a := a) l v 84 := sh.2
  have hv : Crypto a v := hu.change5 cv.frame
  have sr := one_srli (src := 5) (dst := 5) e cv (by decide) (by decide) (by decide)
    (packedStart a <<< (16 : Nat)) (word_set (by decide) _) 16 rfl
  let t := regStep l.actualEntry 84 v 5 ((packedStart a <<< (16 : Nat)) >>> (16 : Nat))
  have ct : At (a := a) l t 88 := sr.2
  refine ⟨t,?_,hv.change5 ct.frame,?_,?_⟩
  · have x8 : s.regs.get? .x8 = some (frameRef a) := h.refPtr
    have obs : observe (address l.actualEntry 78) 78 s = event p 78 [(.read,frameRef a+8,8)] := by
      unfold event
      rw [base];simp [observe,reg,x8]
    rw [obs] at rd
    have path := rd.1.append (sh.1.append sr.1)
    unfold event at path
    rw [base] at path
    unfold retryRead event
    rw [buffer_entry e];exact path
  · unfold AtSite
    rw [buffer_entry e];exact ct.pc
  · rw [← packed_start]
    exact word_set (by decide) _

end Quic.RefLost.RISCV64
