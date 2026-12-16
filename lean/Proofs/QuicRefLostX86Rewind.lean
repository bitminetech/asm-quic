import Proofs.QuicRefLostX86Earlier
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def rewindTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 104,7,[(.write,v+384,8)]⟩]

theorem rewind_store (e : Loaded l a) (targets : Targets (buffers a)) (h : Compared a s)
    (lt : retryAt a < sentWord a) :
    let p := buffers a
    ∃ t, Steps p.entry (rewindTrace p (spacePtr a)) s t ∧ Control a t ∧
      AtSite a t 111 ∧ View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  let p := buffers a
  have f := sent_field a
  have pc := h.pc
  rw [if_pos lt] at pc
  have same : rewind a = retryAt a := if_pos lt
  let t := scalar p.entry s 104
  have step := scalarStep (s := s) 104 (by decide) (h.image e) pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream (by intro bad;exact False.elim ((by decide : (104 : Nat) ≠ 294) bad)) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (spacePtr a+384) (rewind a) := by
    change s.mem.writeSize .q (s.regs.rax+384) s.regs.rcx = _
    rw [h.ptr,h.data,same]
  have done := h.toControl.store (t := t) e (h.view e) f _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [observe,rewindTrace,h.ptr] using step,done.1,rfl,done.2⟩

def afterCompare (a : Invocation os) :=
  let p := buffers a
  if retryAt a < sentWord a then rewindTrace p (spacePtr a) ++ cryptoExit p else returnTrace p

theorem finish_compare (e : Loaded l a) (targets : Targets (buffers a)) (h : Compared a s) :
    ∃ t, Steps (buffers a).entry (afterCompare a) s t ∧ Returned a t ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  by_cases lt : retryAt a < sentWord a
  case neg =>
    have pc := h.pc
    rw [if_neg lt] at pc
    obtain ⟨t,tail,ret,mem⟩ := return_run e targets h.toControl pc
    refine ⟨t,by simpa only [afterCompare,if_neg lt] using tail,ret,?_⟩
    rw [rewind,if_neg lt,sentWord,restore_sent]
    unfold arena
    rw [mem]
    exact h.view e
  obtain ⟨u,step,c,pc,eff⟩ := rewind_store e targets h lt
  obtain ⟨t,tail,ret,mem⟩ := exit_crypto e targets c pc
  refine ⟨t,by simpa only [afterCompare,if_pos lt] using step.append tail,ret,?_⟩
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.X86_64
