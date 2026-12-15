import Proofs.QuicStreamDropX86Phase

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

structure EndState {os : OS} (l : Load os.profile) (a : Invocation os) (t r : Cpu) : Prop where
  run : straight a (returnTrace (buffers a)) t r
  pc : r.rip = continuation l
  arenaEq : arena a r = arena a t
  status : r.regs.rax = 0
  abi : (registered os).abi l a r
  memory : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem r.mem

theorem endState (e : Loaded l a) {t : Cpu}
    (ctl : Restored a t) (pc : t.rip = addr (buffers a).entry 113)
    (mem : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem t.mem) :
    ∃ r, EndState l a t r := by
  let r := returnZero (buffers a).entry t
  obtain ⟨steps,ret,eq,zero,sp,live,regs,env⟩ := return_zero e ctl pc
  have finalPC := ret.trans (buffer_return e)
  have same : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem r.mem := by
    unfold r
    rw [eq]; exact mem
  refine ⟨r,⟨steps,returnTrace_away e.geometry⟩,finalPC,?_,zero,
    ⟨finalPC,sp,live,regs,env⟩,same⟩
  · unfold arena r
    rw [eq]

theorem keepReceive (e : Loaded l a) {first : List Event} {t : Cpu}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = false) : ∃ es r, Completed l a es r := by
  let p := buffers a
  have pc := h.pc
  rw [if_neg (by simp [done])] at pc
  have ctl := h.ctl
  have restored : Restored a t :=
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,ctl.image e,ctl.saved.returning⟩
  have mem : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem t.mem := by
    apply ctl.memory.weaken
    rintro v (st | stk) ok
    · exact ok.1 st
    · exact ok.2.1 stk
  obtain ⟨r,endResult⟩ := endState e restored pc mem
  let middle := clearTrace p (origin a)
  let last := returnTrace p
  have left := h.send.checked.steps
  have right := combine h.clear.1 endResult.run.1
  have full := combine (combine left h.clear.1) endResult.run.1
  obtain ⟨ws,ref⟩ := h.ref
  obtain ⟨tail,shape,tr⟩ := h.shape
  refine ⟨first ++ middle ++ last,r,⟨?_,endResult.pc⟩,?_,?_,endResult.status,endResult.abi,endResult.memory,
    ?_,⟨tail,last,?_,tr,?_⟩,?_⟩
  · simpa only [List.append_nil] using
      (outerPath (p := buffers a) (os := os) full (.stop r))
  · refine ⟨first,s,left,h.valid,Or.inl ⟨middle ++ last,List.append_assoc _ _ _,right,?_⟩⟩
    intro event hit
    exact (List.mem_append.mp hit).elim (h.clear.2 event) (endResult.run.2 event)
  · rw [endResult.arenaEq]
    exact sendOnly h.path a.input.stream a.input.pending a.input.exclusive ref done h.view
  · intro event member
    apply Or.inl
    rcases List.mem_append.mp member with hit | hit
    · exact (List.mem_append.mp hit).elim (h.send.scope event)
        (clear_scope e.geometry _ (stream_fits a) event)
    · exact return_scope e.geometry event hit
  · rw [shape]
  · rw [done]; exact .keep
  · rw [List.length_append,List.length_append]
    have b := h.send.bound
    have cm : middle.length = 4 := rfl
    have lr : last.length = 3 := rfl
    omega

end Quic.StreamDrop.X86_64
