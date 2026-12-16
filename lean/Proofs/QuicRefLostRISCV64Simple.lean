import Proofs.QuicRefLostRISCV64StreamNotify
import Proofs.QuicRefLostRISCV64Retire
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



theorem action_for {dest : Route} (kind : route (tag a) = dest) :
    action (arena a a.initial) (req a) = perform (arena a a.initial) (req a) dest := by
  rw [action_route]
  exact congrArg (perform _ _) kind

theorem retire_run (e : Loaded l a) (present : Scratch a.initial)
    (kind : route (tag a) = .retire) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++
      retireTrace p (frameRef a) (connection a) ++ retireExit p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,h⟩ := dispatch kind e present
  obtain ⟨u,work,c,regs,pc,eff⟩ := retire_store e h
  obtain ⟨t,tail,abi,mem⟩ := exit_retire e c regs.temps pc
  refine ⟨t,(path.append work).append tail,abi,?_⟩
  simp only [update,action_for kind,perform]
  unfold arena
  rw [mem]
  exact eff

theorem advertise_run (e : Loaded l a) (present : Scratch a.initial)
    {mask : Address} (kind : route (tag a) = .advertise mask) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++
      connFlagTrace p (connection a + 72) ++ returnTrace p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,arrived⟩ := dispatch kind e present
  change Testing a s 234 ∧ HasWord s 6 mask at arrived
  obtain ⟨h,bits⟩ := arrived
  have f : Field (buffers a) (connection a + 72) ((req a).conn.toNat+72) :=
    a.input.field 72 (by decide) (by decide)
  obtain ⟨u,work,c,regs,pc,eff⟩ := connFlag e h.toControl h.scratch (h.view e) f h.pc h.connPtr bits
  obtain ⟨t,tail,abi,mem⟩ := return_run e c pc regs.temps
  refine ⟨t,(path.append work).append tail,abi,?_⟩
  simp only [update,action_for kind,perform,setFlag]
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.RISCV64
