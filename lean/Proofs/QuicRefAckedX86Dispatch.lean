import Proofs.QuicRefAckedX86Route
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

def openTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  firstTrace p ++ locateTrace p ++ [tagEvent p ref] ++ routeTrace p k

theorem dispatch (e : Loaded l a) (targets : Targets (buffers a)) :
    ∃ t, Steps (buffers a).entry (openTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      Gate a t ∧ t.rip = addr (buffers a).entry (if tag a = 2 ∨ tag a = 7 then 29 else 115) := by
  obtain ⟨s,r0,f⟩ := boot e targets
  obtain ⟨u,r1,g⟩ := locate_run e targets f
  obtain ⟨v,r2,j⟩ := read_tag e targets g
  obtain ⟨t,r3,h,pc⟩ := route_run e targets j
  exact ⟨t,((r0.append r1).append r2).append r3,h,pc⟩

theorem ignore_run (e : Loaded l a) (targets : Targets (buffers a))
    (skip : ¬ (tag a = 2 ∨ tag a = 7)) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++ returnTrace p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (arena a a.initial) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets [] (arena a a.initial) := by
  obtain ⟨s,path,h,pc⟩ := dispatch e targets
  rw [if_neg skip] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets h.toControl pc
  refine ⟨t,path.append tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)
  · unfold tag at skip
    simp only [Result,action,if_neg skip]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.X86_64
