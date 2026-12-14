import Proofs.QuicHeapAllocX86Allocate

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

theorem continuation (e : LoadedEntry l a) :
    (buffers l.actualEntry a).continuation = returnPC l := by
  obtain ⟨_,_,h⟩ := e.linked
  exact h.2.2.1

def simulation (e : LoadedEntry l a) : Simulation false (buffers l.actualEntry a) Cpu where
  run := Steps l.actualEntry
  hold := Hold (buffers l.actualEntry a) a
  nil := Steps.nil
  append := steps_append
  step := by
    have c : Context (buffers l.actualEntry a) := ⟨e.leases,e.canonicalCode⟩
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
    | grow small fit bound => exact grow c small fit bound h
    | seek enough bound => exact seek c enough bound h
    | skip fits below bound absent =>
      have r := scanEmpty c fits (Nat.le_of_lt below) bound absent h
      rw [if_neg (Nat.ne_of_lt below)] at r
      exact r
    | exhausted fits bound absent =>
      have r := scanEmpty c fits (Nat.le_refl _) bound absent h
      rw [if_pos rfl] at r
      exact r
    | unlink heap bound head present block read succ =>
      exact unlink c heap bound head present block read succ h
    | divide bound lower _ fits header => exact divide c bound lower fits header h
    | allocate bound header _ fits value => exact allocate c bound header fits value h
    | clear => exact clear h
    | finish => exact finish c (by rw [continuation e]; exact e.canonicalReturn) h

theorem sized {off : Nat} (site : off ∈ sites) : off + width off ≤ image.length ∧ 0 < width off := by
  have check : ∀ i : Fin sites.length,
      sites[i] + width sites[i] ≤ image.length ∧ 0 < width sites[i] := by decide +kernel
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp site
  subst off
  exact check i

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  refine equalOfSimulation (registered os) false rfl (fun h => h.leases) (fun h => h.heap) ?_ ?_ ?_
  · intro l a e
    change LoadedEntry l a at e
    obtain ⟨heap⟩ := e.heap
    obtain ⟨t,run,ret,status,stack,live,saved,mem⟩ :=
      (simulation e).exec (route_valid heap).1 (s := a.initial) ⟨rfl,rfl⟩
    have pc := ret.trans (continuation e)
    exact ⟨_,t,⟨run,pc⟩,status,mem,⟨pc,stack,live,saved⟩,rfl⟩
  · intro l a es fs t u e r q
    change LoadedEntry l a at e
    obtain ⟨x,xt⟩ := r
    obtain ⟨y,yt⟩ := q
    refine first_return_unique x y (xt.trans yt.symm) ?_
    intro i site pc
    have v := e.leases.valid ⟨l.actualEntry,image.length⟩ (by simp [buffers])
    have fit := inside_offset v (sized site).1 (sized site).2
    apply e.leases.returnOutside
    rw [continuation e,← xt,pc]
    simpa [addr] using offset_in v fit (show 0 < width i from (sized site).2)
  · intro l a es t e r
    change LoadedEntry l a at e
    obtain ⟨steps,returned⟩ := r
    clear returned
    have v := e.leases.valid ⟨l.actualEntry,image.length⟩ (by simp [buffers])
    generalize a.initial = s at steps
    induction steps with
    | nil => exact ⟨by simp,rfl⟩
    | @next s _ i ins tail site _ _ _ _ ih =>
      constructor
      · intro evt mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact inside_offset v (sized site).1 (sized site).2
        exact ih.1 _ rest
      · have mem : (observe l.actualEntry i s).pc ∈ sites.map (addr l.actualEntry) :=
          List.mem_map.mpr ⟨i,site,rfl⟩
        simp only [registered] at ⊢ ih
        rw [List.filterMap_cons,if_pos mem]
        exact ih.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.HeapAlloc.X86_64
