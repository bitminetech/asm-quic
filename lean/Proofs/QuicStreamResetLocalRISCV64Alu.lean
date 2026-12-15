import Proofs.QuicStreamResetLocalRISCV64Branch
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

theorem alu {off n : Nat} (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s off)
    (pointer : HasWord s 13 (streamPtr a)) (site : off ∈ rvSites)
    (dst : n = 5 ∨ n = 6 ∨ n = 31) (v : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage l.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage l.actualEntry off s) (xreg n) (word n v)))
    (ev : observe (address l.actualEntry off) off s = event (buffers a) off) :
    ∃ t, Steps l.actualEntry [event (buffers a) off] s t ∧
      At (a := a) l t (off + instructionWidth off) ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ current a t = current a s ∧ HasWord t n v ∧
      ∀ j, (j = 5 ∨ j = 6 ∨ j = 31) → j ≠ n → ∀ w, HasWord s j w → HasWord t j w := by
  have ok : WritesReg n := by rcases dst with rfl|rfl|rfl <;> decide
  obtain ⟨run,next⟩ := one_reg e pc site ok v effect
  rw [ev] at run
  refine ⟨_,run,next,⟨regStep_keeps ctl.sp ?_ (by decide) (by decide),
    regStep_keeps ctl.state ?_ (by decide) (by decide),
    regStep_keeps ctl.offset ?_ (by decide) (by decide),ctl.link,ctl.memory⟩,
    regStep_keeps pointer ?_ (by decide) (by decide),rfl,word_set ok _,?_⟩
  all_goals try (rcases dst with rfl|rfl|rfl <;> decide)
  intro j src diff w h
  apply regStep_keeps h
  all_goals rcases dst with rfl|rfl|rfl <;> rcases src with rfl|rfl|rfl <;> first | contradiction | decide

theorem testReset (e : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 16) (pointer : HasWord s 13 (streamPtr a))
    (f : Address) (wf : HasWord s 5 f) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p 16,event p 18,event p 20,event p 22,event p 26] s t ∧
      At (a := a) l t (if f.getLsbD 11 then 64 else 30) ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f) ∧ current a t = current a s := by
  let p := buffers a
  obtain ⟨s16,run16,pc16,ctl16,pointer16,mem16,w16,keep16⟩ :=
    alu (off := 16) (n := 6) e ctl pc pointer (by decide) (by decide) f (by
      have rd0 := stage_reads (s := s) l.actualEntry 16 0 0 (by decide) (by rfl)
      change (rX_bits (r 0)).run (stage l.actualEntry 16 s) = .ok 0 _ at rd0
      have rd5 := stage_reads (s := s) l.actualEntry 16 5 f (by decide) wf
      change (rX_bits (r 5)).run (stage l.actualEntry 16 s) = .ok f _ at rd5
      change (execute_RTYPE (r 5) (r 0) (r 6) .ADD).run _ = _
      simp only [execute_RTYPE,run_bind,run_pure,rd0,rd5]
      erw [xregWrite _ 6 (by decide) _]
      simp [word,xreg]; rfl) (by unfold event; rw [e.link.parent]; rfl)
  obtain ⟨s18,run18,pc18,ctl18,pointer18,mem18,w18,keep18⟩ :=
    alu (off := 18) (n := 31) e ctl16 pc16 pointer16 (by decide) (by decide) 1 (by
      have rd0 := stage_reads (s := s16) l.actualEntry 18 0 0 (by decide) (by rfl)
      change (rX_bits (r 0)).run (stage l.actualEntry 18 s16) = .ok 0 _ at rd0
      change (execute_ITYPE 1 (r 0) (r 31) .ADDI).run _ = _
      simp only [execute_ITYPE,run_bind,run_pure,rd0]
      erw [xregWrite _ 31 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  obtain ⟨s20,run20,pc20,ctl20,pointer20,mem20,w20,keep20⟩ :=
    alu (off := 20) (n := 31) e ctl18 pc18 pointer18 (by decide) (by decide) 2048 (by
      have rd31 := stage_reads (s := s18) l.actualEntry 20 31 1 (by decide) w18
      change (rX_bits (r 31)).run (stage l.actualEntry 20 s18) = .ok 1 _ at rd31
      change (execute_SHIFTIOP 11 (r 31) (r 31) .SLLI).run _ = _
      simp only [execute_SHIFTIOP,run_bind,run_pure,rd31]
      erw [xregWrite _ 31 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  have w6 := keep20 6 (by decide) (by decide) _ (keep18 6 (by decide) (by decide) _ w16)
  obtain ⟨s22,run22,pc22,ctl22,pointer22,mem22,w22,keep22⟩ :=
    alu (off := 22) (n := 6) e ctl20 pc20 pointer20 (by decide) (by decide) (f &&& 2048) (by
      have rd6 := stage_reads (s := s20) l.actualEntry 22 6 f (by decide) w6
      change (rX_bits (r 6)).run (stage l.actualEntry 22 s20) = .ok f _ at rd6
      have rd31 := stage_reads (s := s20) l.actualEntry 22 31 2048 (by decide) w20
      change (rX_bits (r 31)).run (stage l.actualEntry 22 s20) = .ok 2048 _ at rd31
      change (execute_RTYPE (r 31) (r 6) (r 6) .AND).run _ = _
      simp only [execute_RTYPE,run_bind,run_pure,rd6,rd31]
      erw [xregWrite _ 6 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  have saved := keep22 5 (by decide) (by decide) _ (keep20 5 (by decide) (by decide) _ (keep18 5 (by decide) (by decide) _ (keep16 5 (by decide) (by decide) _ (wf))))
  obtain ⟨t,br,atT,ct,ptr,flag,mem⟩ := branchMask (off := 26) (target := 64) e ctl22 pc22 pointer22 f
    saved _ w22 (by decide) 38 rfl (by decide +kernel) (by decide)
    (by unfold event; rw [e.link.parent]; rfl)
  have eq : (if f &&& 2048 ≠ 0 then 64 else 26 + instructionWidth 26) =
      (if f.getLsbD 11 then 64 else 30) := by
    simp only [ne_eq,bitEleven]
    cases f.getLsbD 11 <;> simp <;> rfl
  rw [eq] at atT
  exact ⟨t,steps_append run16 (steps_append run18 (steps_append run20 (steps_append run22 (br)))),atT,ct,ptr,flag,mem.trans (mem22.trans (mem20.trans (mem18.trans (mem16))))⟩

theorem markReset (e : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 30) (pointer : HasWord s 13 (streamPtr a))
    (f : Address) (wf : HasWord s 5 f) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p 30,event p 32,event p 36] s t ∧
      At (a := a) l t 40 ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f ||| 18944) ∧ current a t = current a s := by
  let p := buffers a
  obtain ⟨s30,run30,pc30,ctl30,pointer30,mem30,w30,keep30⟩ :=
    alu (off := 30) (n := 31) e ctl pc pointer (by decide) (by decide) 20480 (by
      change (execute_UTYPE 5 (r 31) .LUI).run _ = _
      simp only [execute_UTYPE,run_bind,run_pure]
      erw [xregWrite _ 31 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  obtain ⟨s32,run32,pc32,ctl32,pointer32,mem32,w32,keep32⟩ :=
    alu (off := 32) (n := 31) e ctl30 pc30 pointer30 (by decide) (by decide) 18944 (by
      have rd31 := stage_reads (s := s30) l.actualEntry 32 31 20480 (by decide) w30
      change (rX_bits (r 31)).run (stage l.actualEntry 32 s30) = .ok 20480 _ at rd31
      change (execute_ITYPE (-1536) (r 31) (r 31) .ADDI).run _ = _
      simp only [execute_ITYPE,run_bind,run_pure,rd31]
      erw [xregWrite _ 31 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  have w5 := keep32 5 (by decide) (by decide) _ (keep30 5 (by decide) (by decide) _ wf)
  obtain ⟨s36,run36,pc36,ctl36,pointer36,mem36,w36,_⟩ :=
    alu (off := 36) (n := 5) e ctl32 pc32 pointer32 (by decide) (by decide) (f ||| 18944) (by
      have rd5 := stage_reads (s := s32) l.actualEntry 36 5 f (by decide) w5
      change (rX_bits (r 5)).run (stage l.actualEntry 36 s32) = .ok f _ at rd5
      have rd31 := stage_reads (s := s32) l.actualEntry 36 31 18944 (by decide) w32
      change (rX_bits (r 31)).run (stage l.actualEntry 36 s32) = .ok 18944 _ at rd31
      change (execute_RTYPE (r 31) (r 5) (r 5) .OR).run _ = _
      simp only [execute_RTYPE,run_bind,run_pure,rd5,rd31]
      erw [xregWrite _ 5 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  exact ⟨s36,steps_append run30 (steps_append run32 (run36)),pc36,ctl36,pointer36,w36,mem36.trans (mem32.trans (mem30))⟩

theorem testReceiver (e : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 40) (pointer : HasWord s 13 (streamPtr a))
    (f : Address) (wf : HasWord s 5 f) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p 40,event p 44] s t ∧
      At (a := a) l t (if f.getLsbD 8 then 52 else 48) ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f) ∧ current a t = current a s := by
  let p := buffers a
  obtain ⟨s40,run40,pc40,ctl40,pointer40,mem40,w40,keep40⟩ :=
    alu (off := 40) (n := 6) e ctl pc pointer (by decide) (by decide) (f &&& 256) (by
      have rd5 := stage_reads (s := s) l.actualEntry 40 5 f (by decide) wf
      change (rX_bits (r 5)).run (stage l.actualEntry 40 s) = .ok f _ at rd5
      change (execute_ITYPE 256 (r 5) (r 6) .ANDI).run _ = _
      simp only [execute_ITYPE,run_bind,run_pure,rd5]
      erw [xregWrite _ 6 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  have saved := keep40 5 (by decide) (by decide) _ (wf)
  obtain ⟨t,br,atT,ct,ptr,flag,mem⟩ := branchMask (off := 44) (target := 52) e ctl40 pc40 pointer40 f
    saved _ w40 (by decide) 8 rfl (by decide +kernel) (by decide)
    (by unfold event; rw [e.link.parent]; rfl)
  have eq : (if f &&& 256 ≠ 0 then 52 else 44 + instructionWidth 44) =
      (if f.getLsbD 8 then 52 else 48) := by
    simp only [ne_eq,StreamDrop.bitEight]
    cases f.getLsbD 8 <;> simp <;> rfl
  rw [eq] at atT
  exact ⟨t,steps_append run40 (br),atT,ct,ptr,flag,mem.trans (mem40)⟩

theorem markStop (e : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 48) (pointer : HasWord s 13 (streamPtr a))
    (f : Address) (wf : HasWord s 5 f) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p 48] s t ∧
      At (a := a) l t 52 ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f ||| 1280) ∧ current a t = current a s := by
  let p := buffers a
  obtain ⟨s48,run48,pc48,ctl48,pointer48,mem48,w48,_⟩ :=
    alu (off := 48) (n := 5) e ctl pc pointer (by decide) (by decide) (f ||| 1280) (by
      have rd5 := stage_reads (s := s) l.actualEntry 48 5 f (by decide) wf
      change (rX_bits (r 5)).run (stage l.actualEntry 48 s) = .ok f _ at rd5
      change (execute_ITYPE 1280 (r 5) (r 5) .ORI).run _ = _
      simp only [execute_ITYPE,run_bind,run_pure,rd5]
      erw [xregWrite _ 5 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  exact ⟨s48,run48,pc48,ctl48,pointer48,w48,mem48⟩

theorem clearPending (e : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 52) (pointer : HasWord s 13 (streamPtr a))
    (f : Address) (wf : HasWord s 5 f) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p 52] s t ∧
      At (a := a) l t 56 ∧ Control a t ∧
      HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f &&& (-13)) ∧ current a t = current a s := by
  let p := buffers a
  obtain ⟨s52,run52,pc52,ctl52,pointer52,mem52,w52,_⟩ :=
    alu (off := 52) (n := 5) e ctl pc pointer (by decide) (by decide) (f &&& (-13)) (by
      have rd5 := stage_reads (s := s) l.actualEntry 52 5 f (by decide) wf
      change (rX_bits (r 5)).run (stage l.actualEntry 52 s) = .ok f _ at rd5
      change (execute_ITYPE (-13) (r 5) (r 5) .ANDI).run _ = _
      simp only [execute_ITYPE,run_bind,run_pure,rd5]
      erw [xregWrite _ 5 (by decide) _]
      rfl) (by unfold event; rw [e.link.parent]; rfl)
  exact ⟨s52,run52,pc52,ctl52,pointer52,w52,mem52⟩

end Quic.StreamResetLocal.RISCV64
