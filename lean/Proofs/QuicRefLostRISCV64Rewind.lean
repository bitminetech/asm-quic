import Proofs.QuicRefLostRISCV64Earlier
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




def rewindTrace (p : Buffers) (v : Address) : List Event :=
  [event p 96 [(.write,v+384,8)]]

theorem rewind_store (e : Loaded l a) (h : Compared a s)
    (lt : retryAt a < sentWord a) :
    let p := buffers a
    ∃ t, Steps p.entry (rewindTrace p (spacePtr a)) s t ∧ Control a t ∧ Scratch t ∧
      AtSite a t 100 ∧ View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  let p := buffers a
  have f := sent_field a
  have pc := h.pc
  rw [if_pos lt] at pc
  have same : rewind a = retryAt a := if_pos lt
  have atStore : At (a := a) l s 96 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have grant : canWrite p (spacePtr a+384) 8 :=
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have value : HasWord s 5 (rewind a) := same.symm ▸ h.data
  have save := one_store8 (base := 10) (src := 5) e atStore
    (by decide) (by decide) (by decide) (spacePtr a) (rewind a) (spacePtr a + 384)
    h.ptr value 384 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 96 s (a.physical (spacePtr a+384)) 8 ((rewind a).setWidth 64)
  have mem : bytes a t = written (bytes a s) (spacePtr a+384) (rewind a) := by
    rw [← written_shift e f]
    apply bytes_mem_congr
    unfold t
    rw [BitVec.setWidth_eq]
    rfl
  have done := h.toControl.store (t := t) e (h.view e) f _ mem
    (store_keeps h.sp (by decide) (by decide)) save.2.frame
  have x10 : s.regs.get? .x10 = some (spacePtr a) := h.ptr
  refine ⟨t,?_,done.1,h.scratch.storeStep,by unfold AtSite; rw [buffer_entry e];exact save.2.pc,done.2⟩
  simpa only [rewindTrace,event,buffer_entry e,observe,reg,x10,Option.getD_some] using save.1

def afterCompare (a : Invocation) :=
  let p := buffers a
  if retryAt a < sentWord a then rewindTrace p (spacePtr a) ++ cryptoExit p else returnTrace p

theorem finish_compare (e : Loaded l a) (h : Compared a s) :
    ∃ t, Steps (buffers a).entry (afterCompare a) s t ∧ Returned a t ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  by_cases lt : retryAt a < sentWord a
  case neg =>
    have pc := h.pc
    rw [if_neg lt] at pc
    obtain ⟨t,tail,ret,mem⟩ := return_run e h.toControl pc h.scratch.temps
    refine ⟨t,by simpa only [afterCompare,if_neg lt] using tail,ret,?_⟩
    rw [rewind,if_neg lt,sentWord,restore_sent]
    unfold arena
    rw [mem]
    exact h.view e
  obtain ⟨u,step,c,regs,pc,eff⟩ := rewind_store e h lt
  obtain ⟨t,tail,ret,mem⟩ := exit_crypto e c regs.temps pc
  refine ⟨t,by simpa only [afterCompare,if_pos lt] using step.append tail,ret,?_⟩
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.RISCV64
