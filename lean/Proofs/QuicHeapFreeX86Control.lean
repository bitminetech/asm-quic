import Proofs.QuicHeapFreeX86Memory

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered

structure Live (p : Buffers) (s : Cpu) : Prop where
  image : HasImage p.entry s.mem
  running : s.ms = none
  rsp : s.regs.rsp = p.stack
  returnWord : s.mem.readSize .q p.stack = p.continuation

structure Frame (s t : Cpu) : Prop where
  running : t.ms = s.ms
  regs : ∀ r, preserved r → t.regs.get r = s.regs.get r
  ambient : ambient t = ambient s

theorem Frame.trans {a b c : Cpu} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.running.trans ab.running, fun r h => (bc.regs r h).trans (ab.regs r h), bc.ambient.trans ab.ambient⟩

private theorem shiftDF (a res : Val) (n : Nat) (cf of af : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q a res n cf of af f).df = f.df := by
  unfold Flags.shiftFlags
  repeat' split
  all_goals rfl

private def Quiet (s t : Cpu) : Prop := Frame s t ∧ t.regs.rsp = s.regs.rsp

private theorem Quiet.refl (s : Cpu) : Quiet s s := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.atPC {s t : Cpu} (h : Quiet s t) (base : Val) (n : Nat) :
    Quiet s (X86_64.atPC base n t) :=
  ⟨⟨h.1.running, h.1.regs, h.1.ambient⟩, h.2⟩

private theorem Quiet.write {s t : Cpu} (h : Quiet s t) (r : GPR) (v : Val)
    (scratch : ¬ preserved r) (notSP : r ≠ .rsp) : Quiet s (write t r v) := by
  refine ⟨⟨h.1.running, ?_, h.1.ambient⟩, ?_⟩
  · intro q hp
    have diff : r ≠ q := fun eq => scratch (eq.symm ▸ hp)
    have keep : (t.regs.set r v).get q = t.regs.get q := by
      cases r <;> cases q <;> simp_all [Regs.get, Regs.set]
    exact keep.trans (h.1.regs q hp)
  · have keep : (t.regs.set r v).rsp = t.regs.rsp := by
      cases r <;> simp_all [Regs.set]
    exact keep.trans h.2

private theorem Quiet.store (s : Cpu) (sz : Size) (address value : Val) :
    Quiet s (store s sz address value) := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.cmp (s : Cpu) (sz : Size) (a b : Val) :
    Quiet s (cmp s sz a b) := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.sum (s : Cpu) (a b : Val) :
    Quiet s (sum s a b) := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.inc (s : Cpu) (a : Val) :
    Quiet s {s with flags := Flags.inc .q a s.flags} := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.logic (s : Cpu) (sz : Size) (a : Val) :
    Quiet s (logic s sz a) := ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩

private theorem Quiet.store_after {s t : Cpu} (h : Quiet s t) (sz : Size) (address value : Val) :
    Quiet s (X86_64.store t sz address value) :=
  ⟨h.1.trans (Quiet.store t sz address value).1, h.2⟩

private theorem Quiet.shift (s : Cpu) : Quiet s (X86_64.shift s) := by
  unfold X86_64.shift
  apply Quiet.write _ .rax _ (by simp [preserved]) (by decide)
  dsimp only
  split
  · exact Quiet.refl _
  · refine ⟨⟨rfl, fun _ _ => rfl, ?_⟩, rfl⟩
    simp only [ambient, Cpu.undefBit, shiftDF]

private theorem Quiet.scan (s : Cpu) (v pc : Val) :
    Quiet s (bitScanStep false .q .r10 v pc s) := by
  unfold bitScanStep
  dsimp only [Cpu.undefBit, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
  split <;> exact ⟨⟨rfl, by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, rfl⟩, rfl⟩

private theorem Quiet.select (s : Cpu) : Quiet s (if s.flags.cf then X86_64.write s .rdx s.regs.rax else s) := by
  split
  · exact Quiet.write (Quiet.refl s) .rdx _ (by simp [preserved]) (by decide)
  · exact Quiet.refl s

set_option maxHeartbeats 1600000 in
theorem retire_frame (base : Val) (s : Cpu) {off : Nat} (site : off ∈ sites) :
    Frame s (retire base s off) ∧ (off ≠ 207 → (retire base s off).regs.rsp = s.regs.rsp) := by
  by_cases terminal : off = 207
  · subst off
    refine ⟨⟨rfl, ?_, rfl⟩, fun no => False.elim (no rfl)⟩
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have quiet : Quiet s (retire base s off) := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try contradiction
    all_goals simp only [retire]
    all_goals try apply Quiet.atPC
    all_goals try solve | exact Quiet.shift _ | exact Quiet.select _
    all_goals try apply Quiet.write
    all_goals
      first
      | exact Quiet.refl _
      | exact Quiet.cmp _ _ _ _
      | exact Quiet.sum _ _ _
      | exact Quiet.logic _ _ _
      | exact Quiet.shift _
      | exact Quiet.inc _ _
      | exact Quiet.scan _ _ _
      | exact Quiet.select _
      | exact Quiet.store _ _ _ _
      | exact Quiet.store_after (Quiet.cmp _ _ _ _) _ _ _
      | solve | simp [preserved] | decide
  exact ⟨quiet.1, fun _ => quiet.2⟩

theorem live_same {p : Buffers} {s t : Cpu} (live : Live p s) (frame : Frame s t)
    (rsp : t.regs.rsp = s.regs.rsp) (same : t.mem = s.mem) : Live p t :=
  ⟨same ▸ live.image, frame.running.trans live.running, rsp.trans live.rsp, same ▸ live.returnWord⟩

theorem live_write {p : Buffers} {s t : Cpu} (live : Live p s) (l : Leases p image.length 8)
    (frame : Frame s t) (rsp : t.regs.rsp = s.regs.rsp) {sz : Size} {a v : Val}
    (mem : t.mem = s.mem.writeSize sz a v) (fit : inside p.stateRegion a sz.bytes) : Live p t :=
  ⟨mem ▸ image_write _ _ _ _ _ live.image (state_apart l fit), frame.running.trans live.running,
    rsp.trans live.rsp, mem ▸ (stack_read_stable l fit).trans live.returnWord⟩

theorem entry_live {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation}
    (entry : LoadedEntry load a) : Live (buffers load.actualEntry a) a.initial :=
  ⟨entry.image, entry.live, rfl, rfl⟩

theorem one_retire {p : Buffers} {s : Cpu} {off : Nat} (site : off ∈ sites)
    (live : Live p s) (pc : s.rip = addr p.entry off)
    (code : ∀ j ∈ sites, canonical (addr p.entry j) = true) (ret : canonical p.continuation = true) :
    Steps p.entry [observe p.entry off s] s (retire p.entry s off) := by
  apply one site live.image live.running pc
  apply retire_effect _ _ _ site pc live.running code
  intro _
  rw [live.rsp, live.returnWord, ret]

theorem flag_zero (s : Cpu) (value : Val) :
    (logic s .q value).flags.zf = decide (value = 0) := by
  have mask : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  simp [logic, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, mask]
  by_cases eq : value = 0 <;> simp_all

end Quic.HeapFree.X86_64
