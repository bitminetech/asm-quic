import Proofs.QuicRefLostRISCV64Crypto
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




def resolveTrace (p : Buffers) : List Event :=
  [event p 62 [(.read,slot p 80,8)],event p 64]

theorem resolve_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (resolveTrace (buffers a)) s t ∧ Crypto a t ∧ AtSite a t 66 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 62 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  have scope := (stackScope e 80 (by decide) (by decide)).1
  have fit := (stackFit e.geometry (d := 80) (by decide)).2.2
  have value : mappedBytes (mapping a s) (slot p 80) 8 = spaceWord a :=
    (mappedWord fit (show bytes a s = bytes a s from rfl)).trans h.result
  have rd := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 80 rfl (slot p 80) rfl scope
  dsimp only at rd
  rw [value] at rd
  let u := regStep l.actualEntry 62 s 10 (spaceWord a)
  have cu : At (a := a) l u 64 := rd.2
  have vu : HasWord u 10 (spaceWord a) := word_set (by decide) _
  have sum := one_add (lhs := 10) (rhs := 18) (dst := 10) e cu (by decide) (by decide)
    (by decide) (by decide) (spaceWord a) (connection a) vu
    (regStep_keeps h.connPtr (by decide) (by decide) (by decide)) rfl
  dsimp only at sum
  rw [BitVec.add_comm (spaceWord a) (connection a)] at sum
  let t := regStep l.actualEntry 64 u 10 (spacePtr a)
  have ct : At (a := a) l t 66 := sum.2
  have obs : observe (address l.actualEntry 62) 62 s = event p 62 [(.read,slot p 80,8)] := by
    have sp : s.regs.get? .x2 = some (frame p) := h.sp
    unfold event
    rw [base]
    simp [observe,reg,sp,slot]
  rw [obs] at rd
  refine ⟨t,?_,⟨⟨?_,ct.frame,h.saved,h.writes⟩,?_,h.stack,h.scratch.regStep.regStep,word_set (by decide) _⟩,?_⟩
  · have path := rd.1.append sum.1
    unfold event at path
    rw [base] at path
    unfold resolveTrace event
    rw [buffer_entry e];exact path
  · exact regStep_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact regStep_keeps (regStep_keeps h.refPtr (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · unfold AtSite;rw [buffer_entry e];exact ct.pc

end Quic.RefLost.RISCV64
