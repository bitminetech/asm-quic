import Proofs.QuicRefLostRISCV64Live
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

theorem streamField (a : Invocation) (ok : answer a ≠ 0) :
    Field (buffers a) (livePtr a + 48) ((answer a).toNat+48) := by
  have fit : (answer a).toNat + 352 ≤ (buffers a).extent := (a.input.live ok).1
  have align : (answer a).toNat % 8 = 0 := (a.input.live ok).2.2
  refine ⟨?_,by omega,by omega⟩
  exact field_pos _ _ 48

theorem hit_run (e : Loaded l a) (z : FindEnv a d) (scratch : Scratch a.initial)
    {mask : Address} (tracked : route (tag a) = .lookup mask) (ok : answer a ≠ 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ liveTrace p) u t ∧ Live a t ∧
      HasWord t 19 mask ∧ AtSite a t (if mask = 0 then 192 else 224) := by
  obtain ⟨s,path,start,held⟩ := prefix_run e scratch tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,bits,pc⟩ := select_run e (ev.found e start) (ev.mask held)
  rw [if_neg ok] at pc
  obtain ⟨t,work,live,flags,next⟩ := live_run e h bits pc
  exact ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append work,live,flags,next⟩

theorem flag_run (e : Loaded l a) (z : FindEnv a d) (scratch : Scratch a.initial)
    {mask : Address} (tracked : route (tag a) = .lookup mask) (ok : answer a ≠ 0) (nz : mask ≠ 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ liveTrace p ++ streamFlagTrace p (livePtr a + 48) ++ flagExit p) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,u,v,path,start,run,len,safe,branch,h,bits,pc⟩ := hit_run e z scratch tracked ok
  rw [if_neg nz] at pc
  obtain ⟨w,step,c,regs,here,eff⟩ := streamFlag e h.toControl h.scratch (h.view e) (streamField a ok) pc h.ptr bits
  obtain ⟨t,tail,abi,mem⟩ := exit_flag e c regs.temps here
  refine ⟨s,u,t,path,start,run,len,safe,(branch.append step).append tail,abi,?_⟩
  have eq : action (arena a a.initial) (req a) = setFlag (arena a a.initial) ((answer a).toNat+48) mask := by
    rw [action_for tracked,perform]
    rw [if_neg (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat ≠ 0 from ok),if_neg nz]
    rfl
  simp only [update,eq,setFlag]
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.RISCV64
