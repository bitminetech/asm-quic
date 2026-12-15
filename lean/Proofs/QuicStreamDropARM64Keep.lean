import Proofs.QuicStreamDropARM64Phase

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

structure EndState {os : OS} (l : Load os.profile) (a : Invocation os) (t r : State) : Prop where
  run : straight a (returnTrace (buffers a)) t r
  pc : r.pc = continuation l
  arenaEq : arena a r = arena a t
  status : reg r 0 = 0
  abi : (registered os).abi l a r
  memory : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem r.mem

theorem endState (e : Loaded l a) {t : State}
    (ctl : Restored a t) (pc : t.pc = pcAt (buffers a) 104)
    (mem : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem t.mem) :
    ∃ r, EndState l a t r := by
  let r := returnZero t
  obtain ⟨steps,ret,eq,zero,sp,live,vec,regs⟩ := return_zero e ctl pc
  have finalPC := ret.trans (buffer_return e)
  have same : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem r.mem := by
    unfold r
    rw [eq]; exact mem
  refine ⟨r,⟨steps,returnTrace_away e.geometry⟩,finalPC,?_,zero,
    ⟨finalPC,sp,live,vec,regs,same.perm⟩,same⟩
  · unfold arena r
    rw [eq]

theorem keepReceive (e : Loaded l a) {first : List Event} {t : State}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = false) : ∃ es r, Completed l a es r := by
  let p := buffers a
  have pc := h.pc
  rw [if_neg (by simp [done])] at pc
  have ctl := h.ctl
  have restored : Restored a t := by
    refine ⟨ctl.sp,ctl.live,ctl.vregs,ctl.regs,ctl.image e,?_,ctl.saved.fp,ctl.saved.lr⟩
    exact fun _ fit => ctl.read e _ _ (Or.inr (Or.inr (stack_inside e.geometry fit (by decide))))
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
    have cm : middle.length = 5 := rfl
    have lr : last.length = 3 := rfl
    omega

end Quic.StreamDrop.ARM64
