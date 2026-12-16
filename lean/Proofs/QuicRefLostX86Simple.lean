import Proofs.QuicRefLostX86StreamNotify
import Proofs.QuicRefLostX86Retire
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

theorem action_for {dest : Route} (kind : route (tag a) = dest) :
    action (arena a a.initial) (req a) = perform (arena a a.initial) (req a) dest := by
  rw [action_route]
  exact congrArg (perform _ _) kind

theorem retire_run (e : Loaded l a) (targets : Targets (buffers a))
    (kind : route (tag a) = .retire) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++
      retireTrace p (frameRef a) (connection a) ++ retireExit p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,h⟩ := dispatch kind e targets
  obtain ⟨u,work,c,pc,eff⟩ := retire_store e targets h
  obtain ⟨t,tail,abi,mem⟩ := exit_retire e targets c pc
  refine ⟨t,(path.append work).append tail,abi,?_⟩
  simp only [update,action_for kind,perform]
  unfold arena
  rw [mem]
  exact eff

theorem advertise_run (e : Loaded l a) (targets : Targets (buffers a))
    {mask : Address} (kind : route (tag a) = .advertise mask) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++
      connFlagTrace p (connection a + 72) ++ returnTrace p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,arrived⟩ := dispatch kind e targets
  change Testing a s 277 ∧ s.regs.rcx = mask at arrived
  obtain ⟨h,bits⟩ := arrived
  have f : Field (buffers a) (connection a + 72) ((req a).conn.toNat+72) :=
    a.input.field 72 (by decide) (by decide)
  obtain ⟨u,work,c,pc,eff⟩ := connFlag e targets h.toControl (h.view e) f h.pc h.connPtr bits
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets c pc
  refine ⟨t,(path.append work).append tail,abi,?_⟩
  simp only [update,action_for kind,perform,setFlag]
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.X86_64
