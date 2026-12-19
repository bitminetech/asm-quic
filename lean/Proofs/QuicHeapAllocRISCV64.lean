import Proofs.QuicHeapAllocRISCV64Start
import Proofs.QuicHeapAllocRISCV64Grow
import Proofs.QuicHeapAllocRISCV64Scan
import Proofs.QuicHeapAllocRISCV64Unlink
import Proofs.QuicHeapAllocRISCV64Split
import Proofs.QuicHeapAllocRISCV64Allocate
import Proofs.QuicHeapAllocRISCV64Finish

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers} {m : Bytes}

theorem continuation (e : LoadedEntry l a) :
    (buffers l.actualEntry a).continuation = returnPC l := by
  obtain ⟨_,_,h⟩ := e.linked
  exact h.2.2.1

def simulation (e : LoadedEntry l a) : Simulation true (buffers l.actualEntry a) RAMMachine where
  run := Steps l.actualEntry
  hold := Hold l a
  nil := Steps.nil
  append := steps_append
  step := by
    intro i j m u z s leg h
    cases leg with
    | oversize heap eq large =>
      subst_vars
      obtain ⟨rfl,rfl⟩ := h
      have r := start e heap
      dsimp only at r
      rw [if_pos large] at r
      exact r
    | beginSizing heap fits =>
      obtain ⟨rfl,rfl⟩ := h
      have r := start e heap
      dsimp only at r
      rw [if_neg (Nat.not_lt.mpr fits)] at r
      exact r
    | grow small fit bound => exact grow e small fit bound h
    | seek enough bound => exact seek e enough bound h
    | skip fits below bound absent => exact skip e fits below bound absent h
    | exhausted fits bound absent => exact exhausted e fits rfl bound absent h
    | unlink heap bound head present block read succ =>
      exact unlink e heap bound head present block read succ h
    | divide bound lower align fits header => exact divide e bound lower align fits header h
    | allocate bound header align fits value => exact allocate e bound header align fits value h
    | clear => exact clear e h
    | finish => exact finish e h

theorem linux_equal : LinuxExpected := by
  refine equalOfSimulation registered true rfl (fun h => h.leases) (fun h => h.heap) ?_ ?_ ?_
  · intro l a e
    change LoadedEntry l a at e
    obtain ⟨heap⟩ := e.heap
    obtain ⟨t,run,pc,status,frame,_,mem⟩ :=
      (simulation e).exec (route_valid heap).1 (s := a.initial) ⟨rfl,rfl⟩
    have link : t.regs.get? .x1 = some (returnPC l) := by
      rw [← frame.1 .x1 (by simp [ScratchRegister])]
      exact e.link
    have word : t.regs.get? .x10 = some 0 := status
    have zero : reg t .x10 = 0 := by rw [reg,word]; rfl
    exact ⟨_,(a,t),⟨rfl,run,pc⟩,zero,mem,⟨pc,link,frame⟩,rfl⟩
  · intro l a es fs t u e r q
    change LoadedEntry l a at e
    rcases t with ⟨b,t⟩
    rcases u with ⟨c,u⟩
    obtain ⟨rfl,x,xt⟩ := r
    obtain ⟨rfl,y,yt⟩ := q
    have unique := first_return_unique x y (xt.trans yt.symm)
    have outside : ∀ i ∈ sites, t.regs.get? .PC ≠ some (l.actualEntry + BitVec.ofNat 64 i) := by
      intro i site pc
      have v := e.leases.valid ⟨l.actualEntry,imageBytes.length⟩ (by simp [buffers])
      have fit := inside_offset v (w := 4) (image_extent i site).2.1 (by decide)
      apply e.leases.returnOutside
      rw [continuation e,Option.some.inj (xt.symm.trans pc)]
      simpa using offset_in v fit (show 0 < 4 by decide)
    obtain ⟨rfl,rfl⟩ := unique outside
    exact ⟨rfl,rfl⟩
  · intro l a es t e r
    change LoadedEntry l a at e
    rcases t with ⟨b,t⟩
    obtain ⟨_,steps,returned⟩ := r
    clear returned
    have v := e.leases.valid ⟨l.actualEntry,imageBytes.length⟩ (by simp [buffers])
    generalize a.initial = s at steps
    induction steps with
    | nil => exact ⟨by simp,rfl⟩
    | @next s _ _ i tail site _ _ _ ih =>
      constructor
      · intro evt mem
        rcases List.mem_cons.mp mem with rfl | rest
        · simp only [registered,List.length_map]
          exact inside_offset v (w := 4) (image_extent i site).2.1 (by decide)
        exact ih.1 _ rest
      · have mem : (observe (l.actualEntry + BitVec.ofNat 64 i) i s).pc ∈
            sites.map (fun j => l.actualEntry + BitVec.ofNat 64 j) := List.mem_map.mpr ⟨i,site,rfl⟩
        simp only [registered] at ⊢ ih
        rw [List.filterMap_cons,if_pos mem]
        exact ih.2

end Quic.HeapAlloc.RISCV64
