import Proofs.QuicStreamDropRISCV64Phase

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

structure EndState (l : Load .linuxRV) (a : Invocation) (t r : RAMMachine) : Prop where
  run : straight a (returnTrace (buffers a)) t r
  pc : r.regs.get? .PC = some (continuation l)
  arenaEq : arena a r = arena a t
  status : reg r .x10 = 0
  exactStatus : r.regs.get? .x10 = some 0
  abi : registered.abi l a (a,r)
  memory : MemoryFrame (fun v => ¬ untouched .linuxRV (buffers a) v) (bytes a a.initial) (bytes a r)

theorem endState (e : Loaded l a) {t : RAMMachine}
    (sp : HasWord t 2 (frame (buffers a)))
    (link : wordAt (bytes a t) (slot (buffers a) 24) = (buffers a).ret)
    (pc : At (a := a) l t 82)
    (mem : MemoryFrame (fun v => ¬ untouched .linuxRV (buffers a) v) (bytes a a.initial) (bytes a t)) :
    ∃ r, EndState l a t r := by
  obtain ⟨r,steps,ret,eq,zero,present,abi⟩ := return_zero e sp link pc
  rw [← buffer_entry e] at steps
  refine ⟨r,⟨steps,returnTrace_away e.geometry⟩,ret,?_,zero,present,⟨ret,abi⟩,?_⟩
  · unfold arena
    rw [eq]
  · rw [eq]; exact mem

theorem keepReceive (e : Loaded l a) {first : List Event} {t : RAMMachine}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = false) : ∃ es r, Completed l a es r := by
  let p := buffers a
  have pc := h.pc
  rw [if_neg (by simp [done])] at pc
  have ctl := h.ctl
  have mem : MemoryFrame (fun v => ¬ untouched .linuxRV (buffers a) v) (bytes a a.initial) (bytes a t) := by
    apply ctl.memory.weaken
    rintro v (st | stk) ok
    · exact ok.1 st
    · exact ok.2.1 stk
  obtain ⟨r,endResult⟩ := endState e ctl.sp ctl.saved.link pc mem
  let middle := clearTrace p (origin a)
  let last := returnTrace p
  have left := h.send.checked.steps
  have right := combine h.clear.1 endResult.run.1
  have full := combine (combine left h.clear.1) endResult.run.1
  obtain ⟨ws,ref⟩ := h.ref
  obtain ⟨tail,shape,tr⟩ := h.shape
  refine ⟨first ++ middle ++ last,r,⟨rfl,?_,endResult.pc⟩,?_,?_,endResult.status,endResult.exactStatus,endResult.abi,endResult.memory,
    ?_,⟨tail,last,?_,tr,?_⟩,?_⟩
  · simpa only [List.append_nil] using
      (outerPath (p := buffers a) full (.stop r))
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
    have lr : last.length = 4 := rfl
    omega

end Quic.StreamDrop.RISCV64
