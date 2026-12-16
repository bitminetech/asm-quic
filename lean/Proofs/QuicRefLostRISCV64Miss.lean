import Proofs.QuicRefLostRISCV64Simple
import Proofs.QuicRefLostRISCV64Select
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




variable {d : Children l}

theorem miss_run (e : Loaded l a) (z : FindEnv a d) (scratch : Scratch a.initial)
    {mask : Address} (tracked : route (tag a) = .lookup mask) (miss : answer a = 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ returnTrace p) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,start,held⟩ := prefix_run e scratch tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,_,pc⟩ := select_run e (ev.found e start) (ev.mask held)
  rw [if_pos miss] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e h.toControl pc h.scratch.temps
  refine ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append tail,abi,?_⟩
  have eq : action (arena a a.initial) (req a) = .ignore := by
    rw [action_for tracked,perform]
    rw [if_pos (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat = 0 from miss)]
  simp only [update,eq]
  unfold arena
  rw [mem]
  exact h.stack.state e.geometry

end Quic.RefLost.RISCV64
