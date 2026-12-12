import Proofs.QuicAssignIDsX86ABI
import Proofs.QuicAssignIDsEqual

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def canonicalTrace (key : Public) : List Access :=
  setupTrace key.entry key.layout ++
    loopTrace key.entry key.stack key.layout (key.peerLimit-key.localCount) key.links

theorem domain {os : OS} (l : Load os.profile) (s : Guest) :
    Domains (key (os := os) l s) (slotFlags s.input) := by
  constructor
  · intro row hr
    exact readRow _ hr (by simp)
  · intro row hr
    exact readRow _ hr (by simp)
  · intro slot hr
    exact writePending _ hr

theorem slotTable {b : Layout} {input : Input} (wf : WellFormed b input) :
    ∀ row ∈ slotFlags input, row.1 < b.streamCount := by
  intro row hr
  obtain ⟨stream, hs, rfl⟩ := List.mem_map.mp hr
  exact wf.slots stream hs

theorem slotNodup {input : Input} (valid : Valid input) : ((slotFlags input).map Prod.fst).Nodup := by
  simpa [slotFlags, List.map_map, Function.comp_def] using valid.2.2

theorem codeApart {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Address} (inside : Fits s.layout.stateRegion a 8) : CodeApart l.actualEntry a := by
  intro i hi j hj
  have extent : image.length = fetchExtent os.profile := by cases os <;> rfl
  have codeFit : Fits (codeRegion os.profile (key (os := os) l s)) l.actualEntry (fetchExtent os.profile) :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have separate := List.pairwise_cons.mp h.geometry.separate
  exact noAlias h.wellFormed.bValid h.geometry.validCode
    (separate.1 _ (by simp)) inside codeFit hi (extent ▸ hj)

theorem stackApart {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Address} (inside : Fits s.layout.stateRegion a 8) :
    ∀ i < 8, ∀ j < 8, address s.machine.regs.rsp i ≠ address a j := by
  intro i hi j hj eq
  have stackFit : Fits (stackRegion os.profile (key (os := os) l s)) s.machine.regs.rsp 8 := by
    cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have separate := List.pairwise_cons.mp h.geometry.separate
  exact noAlias h.wellFormed.bValid h.geometry.validStack
    (separate.1 _ (by simp)) inside stackFit hj hi eq.symm

theorem initialMemory {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    LoopMemory s.layout s.machine.mem s.machine.regs.rsp (returnPC l) s.input.server
      s.input.peerLimit.val (slotFlags s.input) := by
  refine ⟨h.returnWord, h.layout.roleWord, h.layout.peerLimitWord, ?_,
    initialFlagImage s.input.newestFirst h.layout.linkedWords⟩
  rw [h.layout.firstWord]
  unfold headWord slotFlags
  cases s.input.newestFirst <;> rfl

theorem replay {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry (returnPC l) (canonicalTrace (key (os := os) l s)) s.machine t ∧
      t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.machine.regs.rsp + 8 ∧
      preserved s.machine t ∧
      t.mem = assignSlots s.layout s.input.server (requestedSlots s.input) s.input.opened s.machine.mem := by
  obtain ⟨a, wa, ra, pa, ma, conn, table, count, stackA⟩ := setup h
  let credit := s.input.peerLimit.val - s.input.opened
  have limit : s.input.peerLimit.val ≤ 2^60 := h.wellFormed.valid.1
  have openedBound := h.wellFormed.valid.2.1
  have ec : s.input.opened + credit = s.input.peerLimit.val := by unfold credit; omega
  have memA : LoopMemory s.layout a.mem s.machine.regs.rsp (returnPC l) s.input.server
      (s.input.opened+credit) (slotFlags s.input) := by rw [ma, ec]; exact initialMemory h
  obtain ⟨t, wt, pt, live, status, stackT, memory⟩ :=
    runLoop h.wellFormed (codeApart h (fitsConn h.wellFormed (by decide : openedOffset + 8 ≤ connectionSize)))
      (fun _ hs => codeApart h (fitsStream h.wellFormed hs (by decide : idOffset + 8 ≤ streamSize)))
      (fun _ inside => stackApart h inside) (nextCanonical h) h.returnCanonical
      a s.input.opened credit s.input.server (slotFlags s.input) (ec.symm ▸ limit)
      (slotNodup h.wellFormed.valid) (slotTable h.wellFormed) ra pa stackA ⟨conn,table,count⟩ memA
  have whole := wa.append wt
  exact ⟨t, whole.execute pt, pt, live, status, stackT, whole.preserved h.live live,
    by simpa only [ma] using memory⟩

theorem allResults (os : OS) : Across (registered os) fun l s es t =>
    es = canonicalTrace (key (os := os) l s) ∧
    t.machine.rip = returnPC l ∧ t.machine.ms = none ∧ t.machine.regs.rax = 0 ∧
    t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧ preserved s.machine t.machine ∧
    t.machine.mem = assignSlots s.layout s.input.server (requestedSlots s.input) s.input.opened s.machine.mem := by
  intro l s es t h r
  obtain ⟨actual, run, results⟩ := replay h
  obtain ⟨trace, machine⟩ := deterministic r.2.2.2 run
  exact ⟨trace, machine.symm ▸ results⟩

theorem x86_64_equal (os : OS) : Baseline.Equal (requirements (registered os)) := by
  apply baseline (registered os)
  · intro l s es t h r
    obtain ⟨_, _, _, status, _, _, memory⟩ := allResults os l s es t h r
    refine ⟨status, ?_, trivial, ?_⟩
    · constructor
      · change t.machine.mem.readSize .q s.layout.openedWord = _
        rw [memory, assignCount _ _ _ _ _ h.layout.countWord, opened_count,
          ← List.length_map (f := Assignment.slot), plannedSlots]
        rfl
      · intro assignment member
        change t.machine.mem.readSize .q (s.layout.idWord assignment.slot) = _
        rw [memory]
        exact exactID h.wellFormed _ assignment member
    · intro addr outside
      change t.machine.mem.read addr = s.machine.mem.read addr
      rw [memory]
      exact exactFrame h.wellFormed _ _ outside
  · intro l s es t h r
    have trace := (allResults os l s es t h r).1
    refine ⟨h.borrowed, ?_⟩
    rw [trace]
    intro event mem
    rcases List.mem_append.mp mem with setup | loop
    · exact setupAllowed h event setup
    · exact loopAllowed h _ _ (domain l s) loop
  · intro l s es t h r
    obtain ⟨_, pc, live, _, stack, kept, _⟩ := allResults os l s es t h r
    exact ⟨pc, live, stack, kept⟩
  · intro l s h
    obtain ⟨t, run, _⟩ := replay h
    exact ⟨canonicalTrace (key (os := os) l s), {s with machine := t}, rfl, rfl, rfl, run⟩
  · intro l s es t h r
    rw [(allResults os l s es t h r).1]
    exact workFits _ _ _ _ _ (slotNodup h.wellFormed.valid)
  · intro l l' s s' es es' t t' h h' r r' same
    rw [(allResults os l s es t h r).1, (allResults os l' s' es' t' h' r').1]
    exact congrArg canonicalTrace same
  · intro l s es t h r
    obtain ⟨_, _, _, _, _, kept, _⟩ := allResults os l s es t h r
    exact kept.2.2.1.symm

theorem linux_equal : LinuxExpected := x86_64_equal .linux
theorem macos_equal : MacosExpected := x86_64_equal .macos
theorem windows_equal : WindowsExpected := x86_64_equal .windows

end Quic.AssignIDs.X86_64
