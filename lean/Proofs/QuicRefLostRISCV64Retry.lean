import Proofs.QuicRefLostRISCV64Resume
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




variable {d : Children l} {z : LossLink d}


def retryTrace (p : Buffers) (ref : Address) :=
  selectTrace p ++ liveTrace p ++ offsetTrace p ref ++ paramTrace p ref ++ fillTrace p ++
    (streamSetup p ++ [callEvent p .stream])

theorem retry_run (e : Loaded l a) (env : FindEnv a d) (y : StreamEnv a z)
    (scratch : Scratch a.initial) (tracked : route (tag a) = .lookup 0) (ok : answer a ≠ 0) :
    let p := buffers a
    ∃ s u v es w t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧ RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (retryTrace p (frameRef a)) u v ∧ Launched a .stream v ∧
      StreamRun a z (answer a) v es w ∧ es.length ≤ 312 ∧
      (∃ h : StreamStart a v, ChildTrace (h.handoff e y tracked ok).data.key es) ∧
      Steps p.entry (streamExit p) w t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,u,r,path,start,run,len,safe,branch,h,_,pc⟩ := hit_run e env scratch tracked ok
  rw [if_pos rfl] at pc
  obtain ⟨r1,offset,h1⟩ := offset_run e h pc
  obtain ⟨r2,param,h2⟩ := param_run e h1
  obtain ⟨r3,fill,h3⟩ := fill_run e h2
  obtain ⟨v,setup,h4⟩ := stream_start e h3
  obtain ⟨es,w,t,child,bound,shown,tail,ret,eff⟩ := h4.resume e y tracked ok
  exact ⟨s,u,v,es,w,t,path,start,run,len,safe,(((branch.append offset).append param).append fill).append setup,
    h4.toLaunched,child,bound,⟨h4,shown⟩,tail,ret,eff⟩

end Quic.RefLost.RISCV64
