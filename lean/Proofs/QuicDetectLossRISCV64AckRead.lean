import Proofs.QuicDetectLossRISCV64Clear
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

structure AckState (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  view : View (buffers a) (arena a s) (clearView a)
  number : HasWord s 23 (largest a)

def readTrace (p : Buffers) (ptr : Address) := [event p 68 [(.read,ptr+16,8)]]

theorem ack_read (e : Loaded l a) (h : Reset a s) :
    ∃ t, Steps (buffers a).entry (readTrace (buffers a) (spacePtr a)) s t ∧ AckState a t 72 := by
  let p := buffers a
  have pc : At (a := a) l s 68 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have f := ack_field a
  have grant : canRead p (spacePtr a+16) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 19) (dst := 23) e pc (by decide) (by decide) (by decide)
    (spacePtr a) h.ptr 16 rfl (spacePtr a+16) rfl grant
  have val : mappedBytes (mapping a s) (spacePtr a+16) 8 = largest a :=
    (prior_word h.view e f).trans (cleared_number _ _ _)
  dsimp only at rd
  rw [val] at rd
  let t := regStep l.actualEntry 68 s 23 (largest a)
  refine ⟨t,?_,⟨regStep_keeps h.sp (by decide) (by decide) (by decide),rd.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact rd.2.pc,
    regStep_keeps (h.base) (by decide) (by decide) (by decide),
    regStep_keeps (h.index) (by decide) (by decide) (by decide),
    regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.ptr (by decide) (by decide) (by decide),h.view,word_set (by decide) _⟩
  have z : s.regs.get? .x19 = some (spacePtr a) := h.ptr
  simpa only [readTrace,event,buffer_entry e,observe,reg,z,Option.getD_some] using rd.1

end Quic.DetectLoss.Machine.RISCV64
