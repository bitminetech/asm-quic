import Requirements.QuicPut16X86_64Equal
import Proofs.QuicPut16X86_64

namespace Quic.Put16.X86_64
open X86

theorem execution : Execution := by
  intro base s entry
  exact runFetched_call s base entry.live entry.image entry.ip entry.codeOutput

theorem fetched_effect (base : Val) (s : Cpu) (entry : Entry base s) :
    (final base s).mem = (s.mem.write s.regs.rsi (s.mem.read (s.regs.rdi + 1))).write
      (s.regs.rsi + 1) (s.mem.read s.regs.rdi) ∧
    (final base s).rip = s.mem.readSize .q s.regs.rsp ∧
    (final base s).regs.rsp = s.regs.rsp + 8 ∧ (final base s).regs.rax = 0 ∧
    (final base s).ms = none := by
  obtain ⟨last, run, mem, rip, rsp, rax, live, _⟩ := fetched_reference s base entry.live
    entry.image entry.ip entry.codeOutput entry.stackOutput entry.target
  have same : last = execute s := Option.some.inj (run.symm.trans (runFetched_call s base entry.live entry.image entry.ip entry.codeOutput))
  subst last
  exact ⟨mem, rip, rsp, rax, live⟩

theorem reference_guarantee : ReferenceGuarantee := by
  intro base s entry
  have ne : s.regs.rsi + 1 ≠ s.regs.rsi := by
    intro h
    change s.regs.rsi + (1#64) = s.regs.rsi at h
    have e := congrArg (fun x : BitVec 64 => x - s.regs.rsi) h
    dsimp only at e
    rw [BitVec.add_comm s.regs.rsi (1#64), BitVec.add_sub_cancel] at e
    simp only [BitVec.sub_self] at e
    exact (by decide : (1#64) ≠ 0) e
  have mem := (fetched_effect base s entry).1
  have ref := reference_input s.mem s.regs.rdi
  have ref' := congrArg (List.map UInt8.toBitVec) ref
  simp only [List.map_cons, List.map_nil, UInt8.toBitVec_ofNat', BitVec.ofNat_toNat] at ref'
  simpa [outputBytes, mem, Mem.read_write_same, Mem.read_write_ne, ne, Ne.symm ne] using ref'.symm

theorem prior_independent : PriorIndependent := by
  intro b₁ b₂ s₁ s₂ e₁ e₂ same
  rw [reference_guarantee b₁ s₁ e₁, reference_guarantee b₂ s₂ e₂, same]

theorem frame_guarantee : FrameGuarantee := by
  intro base s entry a h0 h1
  rw [(fetched_effect base s entry).1]
  rw [Mem.read_write_ne _ _ _ _ h1, Mem.read_write_ne _ _ _ _ h0]

theorem call_guarantee : CallGuarantee := by
  intro base s entry
  have effect := fetched_effect base s entry
  have body := body_effect s entry.live
  have same : (executeBody s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [body.1]
    exact output_preserves_return _ _ _ _ entry.stackOutput
  have valid : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true := by
    simpa only [same] using entry.target
  have ret := return_effect (executeBody s) body.2.2 (by simpa [body.2.1] using valid)
  have ex : execute s = step ⟨.ret, 1⟩ (executeBody s) := rfl
  have regs := ret.2.2.1
  refine ⟨effect.2.1, effect.2.2.1, effect.2.2.2.1, effect.2.2.2.2, ?_⟩
  simp [final, ex, regs, body.2.1]

theorem public_trace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ _ _ eq
  rcases eq with ⟨hb, hi, ho, hs⟩
  simp [observations, hb, hi, ho, hs]

theorem coverage : Coverage := by unfold Coverage; decide +kernel

theorem equal : EqualExpected := by
  exact ⟨call_guarantee, frame_guarantee, reference_guarantee, prior_independent,
    call_guarantee, reference_guarantee, frame_guarantee, frame_guarantee,
    frame_guarantee, frame_guarantee, frame_guarantee, frame_guarantee,
    frame_guarantee, call_guarantee, call_guarantee, frame_guarantee,
    execution, execution, execution, public_trace, public_trace, public_trace,
    coverage, reference_guarantee, coverage, frame_guarantee, frame_guarantee,
    frame_guarantee, call_guarantee⟩

#print axioms equal
end Quic.Put16.X86_64
