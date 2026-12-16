import Proofs.QuicRefAckedRISCV64AfterMark
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem liveSafe (e : Loaded l a) :
    ∀ ev ∈ liveTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  simp only [liveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 54 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  · apply siteBound g 58 (by decide)
    simp
  · apply siteBound g 60 (by decide)
    simp

def resetTrace (p : Buffers) (ref : Address) :=
  selectTrace p ++ liveTrace p ref ++ (markSetup p ++ [callEvent p .reset])

theorem resetSafe (e : Loaded l a) :
    ∀ ev ∈ resetTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  simp only [resetTrace,List.mem_append,List.mem_singleton] at hit
  rcases hit with (sel|live)|(setup|rfl)
  · exact selectSafe g _ sel
  · exact liveSafe e _ live
  · simp only [markSetup,List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · apply siteBound g 96 (by decide)
      simp
    · apply siteBound g 98 (by decide)
      simp
  · exact callSafe g .reset

theorem reset_run (e : Loaded l a) (z : FindEnv a d) (r : MarkEnv a d) (scratch : Scratch a.initial)
    (reset : tag a = 7) (live : answer a ≠ 0) :
    let p := buffers a
    ∃ s u w y t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (resetTrace p (frameRef a)) u w ∧
      Launched a .reset w ∧ MarkRun a (d.load .reset) w (markTrace a) y ∧
      (markTrace a).length ≤ 5 ∧ StreamResetAcked.Registered.Footprint .linuxRV (markKey a) ∧
      Steps p.entry (returnTrace p) y t ∧ Returned a t ∧
      View p (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets []
        (resetSlot (arena a a.initial) (answer a).toNat) := by
  obtain ⟨s,path,start⟩ := prefix_run e scratch (Or.inr reset)
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,pc⟩ := select_run e (ev.found e start)
  rw [if_neg live] at pc
  obtain ⟨b,test,selected,landing⟩ := live_run e h pc
  rw [if_pos reset] at landing
  obtain ⟨w,call,mark⟩ := mark_start e selected landing
  have flags := flags_slot e live
  obtain ⟨ms,y,done⟩ := mark.total e z r flags
  obtain ⟨out,log,short,area⟩ := done.evidence e mark flags
  subst ms
  obtain ⟨control,back,view⟩ := out.after e mark flags
  have present : StreamAdvance.RISCV64.Scratch y := by
    intro q member
    have old := mark.scratch.temps q member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [out.keeps _ (by decide) (by decide) (by decide) (by decide)] <;> exact old
  obtain ⟨t,tail,abi,mem⟩ := return_run e control back present
  refine ⟨s,u,w,y,t,path,start.toLaunched,run,len,safe,(branch.append test).append call,
    mark.toLaunched,done,short,area,tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact view
  · unfold tag at reset
    unfold answer at live ⊢
    simp only [Result,action,if_pos (Or.inr reset : arena a a.initial (input a).toNat = 2 ∨ arena a a.initial (input a).toNat = 7),if_neg live,if_pos reset]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.RISCV64
