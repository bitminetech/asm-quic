import Proofs.QuicRefAckedX86AfterMark
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}

theorem liveSafe (e : Loaded l a) :
    ∀ ev ∈ liveTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  simp only [liveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 46 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  · apply siteBound g 50 2 (by decide) (by decide)
    simp

def resetTrace (p : Buffers) (ref : Address) :=
  selectTrace p ++ liveTrace p ref ++ (markSetup p ++ [callEvent p .reset])

theorem resetSafe (e : Loaded l a) :
    ∀ ev ∈ resetTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  simp only [resetTrace,List.mem_append,List.mem_singleton] at hit
  rcases hit with (sel|live)|(setup|rfl)
  · exact selectSafe g _ sel
  · exact liveSafe e _ live
  · simp only [markSetup,List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · apply siteBound g 103 3 (by decide) (by decide)
      simp
    · apply siteBound g 106 4 (by decide) (by decide)
      simp
  · exact callSafe g .reset

theorem reset_run (e : Loaded l a) (z : FindEnv a d) (r : MarkEnv a d) (targets : Targets (buffers a))
    (reset : tag a = 7) (live : answer a ≠ 0) :
    let p := buffers a
    ∃ s u w y t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) p.extent ∧
      Steps p.entry (resetTrace p (frameRef a)) u w ∧
      Launched a .reset w ∧ MarkRun (d.load .reset) w (markTrace a) y ∧
      (markTrace a).length ≤ 5 ∧ StreamResetAcked.Registered.Footprint os.profile (markKey a) ∧
      Steps p.entry (returnTrace p) y t ∧ Returned a t ∧
      View p (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets []
        (resetSlot (arena a a.initial) (answer a).toNat) := by
  obtain ⟨s,path,start⟩ := prefix_run e targets (Or.inr reset)
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,pc⟩ := select_run e targets (ev.found e start)
  rw [if_neg live] at pc
  obtain ⟨b,test,selected,landing⟩ := live_run e targets h pc
  rw [if_pos reset] at landing
  obtain ⟨w,call,mark⟩ := mark_start e targets selected landing
  have flags := flags_slot e live
  obtain ⟨ms,y,done⟩ := mark.total e r flags
  obtain ⟨out,log,short,area⟩ := done.evidence e mark flags
  subst ms
  obtain ⟨control,back,view⟩ := out.after e mark flags
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets control back
  refine ⟨s,u,w,y,t,path,start.toLaunched,run,len,safe,(branch.append test).append call,
    mark.toLaunched,done,short,area,tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact view
  · unfold tag at reset
    unfold answer at live ⊢
    simp only [Result,action,if_pos (Or.inr reset : arena a a.initial (input a).toNat = 2 ∨ arena a a.initial (input a).toNat = 7),if_neg live,if_pos reset]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.X86_64
