import Proofs.QuicStreamAckedRISCV64Cut
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def replaceTrace (p : Buffers) (q : Nat) : List Event :=
  [event p 124,
   event p 126 [(.read,ptr p q + 296,8)],
   event p 130,
   event p 132 [(.write,ptr p q + 200,1)],
   event p 136,
   event p 140]

theorem replaceSafe (g : Geometry .linuxRV p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ replaceTrace p q, allowed .linuxRV p ev := by
  intro ev mem
  simp only [replaceTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 124 (by decide); simp
  · apply siteBound g 126 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 296 8 (by decide) (by decide))
  · apply siteBound g 130 (by decide); simp
  · apply siteBound g 132 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 200 1 (by decide) (by decide))
  · apply siteBound g 136 (by decide); simp
  · apply siteBound g 140 (by decide); simp

theorem replace_run (e : Loaded l a) {r last : Interval}
    (h : Checkpoint a s r 124) (low : HasWord s 12 last.start)
    (high : readWord (arena a s) ((input a).stream+296) = last.stop) :
    ∃ t, Steps (buffers a).entry (replaceTrace (buffers a) (input a).stream) s t ∧
      AddArgs a t 142 last ∧ arena a t = truncate (arena a s) (input a).stream := by
  let p := buffers a
  obtain ⟨w,out⟩ := cut_spec e (bytes a s)
  have get : wordAt (bytes a s) (streamPtr a + 296) = last.stop :=
    (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 296 (by decide)).trans high
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 124 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  obtain ⟨s124,run124,pc124,m124,r124,w124_2,w124_8,w124_9,w124_12,w124_19⟩ :
      ∃ u, Steps l.actualEntry [event p 124] s u ∧
        At (a := a) l u 126 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (last.start) ∧
        HasWord u 19 (last.start) := by
    have step := one_add (lhs := 0) (rhs := 12) (dst := 19) e atSite (by decide) (by decide)
      (by decide) (by decide) 0 _ rfl low rfl
    dsimp only at step
    rw [show (0 : Address) + last.start = last.start by simp] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 124) 124 s = event p 124 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.scratch.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      regStep_keeps h.ptr (by decide) (by decide) (by decide),
      regStep_keeps h.state (by decide) (by decide) (by decide),
      regStep_keeps low (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  obtain ⟨s126,run126,pc126,m126,r126,w126_2,w126_8,w126_9,w126_12,w126_19,w126_20⟩ :
      ∃ u, Steps l.actualEntry [event p 126 [(.read,streamPtr a + 296,8)]] s124 u ∧
        At (a := a) l u 130 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (last.start) ∧
        HasWord u 19 (last.start) ∧
        HasWord u 20 (last.stop) := by
    obtain ⟨rd,_,fit⟩ := ram_scope e (d := 296) (by decide) (by decide)
    have step := one_load8 (src := 8) (dst := 20) e pc124 (by decide) (by decide) (by decide)
      _ w124_8 296 rfl (streamPtr a + 296) rfl rd
    dsimp only at step
    rw [mappedWord (v := streamPtr a + 296) fit m124,get] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 126) 126 s124 = event p 126 [(.read,streamPtr a + 296,8)] := by
      unfold event
      rw [base]
      have eq : s124.regs.get? .x8 = some (streamPtr a) := w124_8
      have ptr : reg s124 .x8 = streamPtr a := by rw [reg,eq]; rfl
      simp only [observe,ptr]
    rw [obs] at ran
    exact ⟨_,ran,hNext,m124, r124.regStep,
      regStep_keeps w124_2 (by decide) (by decide) (by decide),
      regStep_keeps w124_8 (by decide) (by decide) (by decide),
      regStep_keeps w124_9 (by decide) (by decide) (by decide),
      regStep_keeps w124_12 (by decide) (by decide) (by decide),
      regStep_keeps w124_19 (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  obtain ⟨s130,run130,pc130,m130,r130,w130_2,w130_8,w130_9,w130_12,w130_19,w130_20⟩ :
      ∃ u, Steps l.actualEntry [event p 130] s126 u ∧
        At (a := a) l u 132 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (5) ∧
        HasWord u 19 (last.start) ∧
        HasWord u 20 (last.stop) := by
    have step := one_addi (src := 0) (dst := 12) e pc126 (by decide) (by decide) (by decide) 0 rfl 5 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 130) 130 s126 = event p 130 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m126, r126.regStep,
      regStep_keeps w126_2 (by decide) (by decide) (by decide),
      regStep_keeps w126_8 (by decide) (by decide) (by decide),
      regStep_keeps w126_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w126_19 (by decide) (by decide) (by decide),
      regStep_keeps w126_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s132,run132,pc132,m132,r132,w132_2,w132_8,w132_9,w132_19,w132_20⟩ :
      ∃ u, Steps l.actualEntry [event p 132 [(.write,streamPtr a + 200,1)]] s130 u ∧
        At (a := a) l u 136 ∧ bytes a u = cut a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 19 (last.start) ∧
        HasWord u 20 (last.stop) := by
    have step := one_store1 (base := 8) (src := 12) e pc130 (by decide) (by decide) (by decide)
      _ _ (streamPtr a + 200) w130_8 w130_12 200 rfl rfl (can_cut e)
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 132) 132 s130 = event p 132 [(.write,streamPtr a + 200,1)] := by
      unfold event
      rw [base]
      have eq : s130.regs.get? .x8 = some (streamPtr a) := w130_8
      have ptr : reg s130 .x8 = streamPtr a := by rw [reg,eq]; rfl
      simp only [observe,ptr]
    rw [obs] at ran
    exact ⟨_,ran,hNext,(cutBytes e s130).trans (congrArg (cut a) m130), r130.storeStep,
      store_keeps w130_2 (by decide) (by decide),
      store_keeps w130_8 (by decide) (by decide),
      store_keeps w130_9 (by decide) (by decide),
      store_keeps w130_19 (by decide) (by decide),
      store_keeps w130_20 (by decide) (by decide)⟩
  obtain ⟨s136,run136,pc136,m136,r136,w136_2,w136_8,w136_9,w136_10,w136_19,w136_20⟩ :
      ∃ u, Steps l.actualEntry [event p 136] s132 u ∧
        At (a := a) l u 140 ∧ bytes a u = cut a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 19 (last.start) ∧
        HasWord u 20 (last.stop) := by
    have step := one_addi (src := 8) (dst := 10) e pc132 (by decide) (by decide) (by decide) _ w132_8 200 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 136) 136 s132 = event p 136 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m132, r132.regStep,
      regStep_keeps w132_2 (by decide) (by decide) (by decide),
      regStep_keeps w132_8 (by decide) (by decide) (by decide),
      regStep_keeps w132_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w132_19 (by decide) (by decide) (by decide),
      regStep_keeps w132_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s140,run140,pc140,m140,r140,w140_2,w140_8,w140_9,w140_10,w140_11,w140_19,w140_20⟩ :
      ∃ u, Steps l.actualEntry [event p 140] s136 u ∧
        At (a := a) l u 142 ∧ bytes a u = cut a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 11 (slot p 80) ∧
        HasWord u 19 (last.start) ∧
        HasWord u 20 (last.stop) := by
    have step := one_addi (src := 2) (dst := 11) e pc136 (by decide) (by decide) (by decide) _ w136_2 80 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 140) 140 s136 = event p 140 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m136, r136.regStep,
      regStep_keeps w136_2 (by decide) (by decide) (by decide),
      regStep_keeps w136_8 (by decide) (by decide) (by decide),
      regStep_keeps w136_9 (by decide) (by decide) (by decide),
      regStep_keeps w136_10 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w136_19 (by decide) (by decide) (by decide),
      regStep_keeps w136_20 (by decide) (by decide) (by decide)⟩
  have path := run124.append (run126.append (run130.append (run132.append (run136.append (run140)))))
  rw [← base] at path
  refine ⟨s140,path,⟨⟨⟨w140_2,pc140.frame,?_,?_⟩,w140_9,w140_8,w140_19,w140_20⟩,
    ?_,w140_10,w140_11,r140,?_⟩,?_⟩
  · rw [m140]; exact h.saved.stateWrite e.geometry w
  · rw [m140]; exact h.writes.trans (w.weaken fun _ => Or.inl)
  · unfold Located; rw [buffer_entry e]; exact pc140.pc
  · rw [m140]; exact h.packet.stateWrite e.geometry w
  · unfold arena; rw [m140]; exact out

end Quic.StreamAcked.RISCV64
