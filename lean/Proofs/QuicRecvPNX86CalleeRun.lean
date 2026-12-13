import Proofs.QuicRecvPNX86CalleeBounds

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Insert
open Quic.RangeInsert.X86_64

theorem run {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = Linked.insertEntry l) (live : s.ms = none) (working : WorkingMem g s.mem)
    (saved : SavedWords g s.mem) (stack : s.regs.rsp = frame g.machine) (space : s.regs.rdi = g.layout.space.base)
    (returnWord : returnAddress s = Linked.addr l.actualEntry 231) :
    ∃ t, Fragment l s ((callTrace (Linked.insertEntry l) s).map (traceAccess (Linked.insertEntry l))) [] t ∧
      t.rip = Linked.addr l.actualEntry 231 ∧ t.regs.rsp = bodyStack g ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangeInsert.status (count s).toNat (index s).toNat).toBitVec ∧
      t.mem = callMemory s ∧ WorkingMem g t.mem ∧ SavedWords g t.mem ∧
      (∀ r, Quic.RangeInsert.X86_64.preserved r → t.regs.get r = s.regs.get r) ∧
      (callTrace (Linked.insertEntry l) s).length ≤ 144 := by
  have ready := entry loaded pc live working stack space returnWord
  obtain ⟨t, trace, bound, ret, sp, live', status, mem, savedRegs⟩ :=
    Quic.RangeInsert.X86_64.call (Linked.insertEntry l) s ready
  have image : Quic.RecvPN.X86_64.HasImage s.mem (Linked.insertEntry l) Linked.insertX86.bytes := by
    simpa only [insertBytes] using ready.image
  obtain ⟨frag, _, final⟩ := rebind loaded trace image (tags _ _) (by
    intro e he a store i hi j hj same
    have fits := writes loaded space he a store
    exact spaceAgainstCode loaded fits (r := insertRegion l)
      (by simp [x86CodeRegions]) j hj i hi same.symm)
    (P := fun m => WorkingMem g m ∧ SavedWords g m) ⟨working, saved⟩ (by
    intro e he a store m v h
    have fits := writes loaded space he a store
    exact ⟨keepWorking loaded h.1 (Or.inr fits), spaceFitsSaved loaded h.2 fits⟩)
  refine ⟨t, frag, ret.trans returnWord, ?_, live', status, mem, final.1, final.2, savedRegs, bound⟩
  rw [sp, stack]
  rfl

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

theorem run {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = Linked.removeEntry l) (live : s.ms = none) (working : WorkingMem g s.mem)
    (saved : SavedWords g s.mem) (stack : s.regs.rsp = frame g.machine) (space : s.regs.rdi = g.layout.space.base)
    (returnWord : returnAddress s = Linked.addr l.actualEntry 167) :
    ∃ t, Fragment l s ((callTrace (Linked.removeEntry l) s).map (traceAccess (Linked.removeEntry l))) [] t ∧
      t.rip = Linked.addr l.actualEntry 167 ∧ t.regs.rsp = bodyStack g ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangeRemove.status (count s).toNat (index s).toNat).toBitVec ∧
      t.mem = callMemory s ∧ WorkingMem g t.mem ∧ SavedWords g t.mem ∧
      (∀ r, Quic.RangeRemove.X86_64.preserved r → t.regs.get r = s.regs.get r) ∧
      (callTrace (Linked.removeEntry l) s).length ≤ 146 := by
  have ready := entry loaded pc live working stack space returnWord
  have h := trace_length (Linked.removeEntry l) s
  have bound := h.1.symm ▸ h.2
  obtain ⟨t, trace, ret, sp, live', status, mem, savedRegs⟩ :=
    Quic.RangeRemove.X86_64.call_traced (Linked.removeEntry l) s ready
  have image : Quic.RecvPN.X86_64.HasImage s.mem (Linked.removeEntry l) Linked.removeX86.bytes := by
    simpa only [removeBytes] using ready.image
  obtain ⟨frag, _, final⟩ := rebind loaded trace image (tags _ _) (by
    intro e he a store i hi j hj same
    have fits := writes loaded space he a store
    exact spaceAgainstCode loaded fits (r := removeRegion l)
      (by simp [x86CodeRegions]) j hj i hi same.symm)
    (P := fun m => WorkingMem g m ∧ SavedWords g m) ⟨working, saved⟩ (by
    intro e he a store m v h
    have fits := writes loaded space he a store
    exact ⟨keepWorking loaded h.1 (Or.inr fits), spaceFitsSaved loaded h.2 fits⟩)
  refine ⟨t, frag, ret.trans returnWord, ?_, live', status, mem, final.1, final.2, savedRegs, bound⟩
  rw [sp, stack]
  rfl

end Remove

end Quic.RecvPN.X86_64
