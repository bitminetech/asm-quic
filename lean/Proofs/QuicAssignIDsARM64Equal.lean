import Proofs.QuicAssignIDsARM64Safety
import Proofs.QuicAssignIDsEqual

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def canonicalTrace (k : Public) : List Access :=
  setupTrace k.entry k.layout ++ loopTrace k.entry k.layout (k.peerLimit-k.localCount) k.links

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

theorem initialLoopMemory {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) : LoopMemory s.layout s.machine.mem s.input.server (slotFlags s.input) := by
  refine ⟨?_, h.layout.roleWord, ?_, initialFlagImage s.input.newestFirst h.layout.linkedWords⟩
  · have slots := domain (os := os) l s
    constructor
    · exact h.readable _ (readFixed _ (by simp [key, publicKey]))
    · exact h.readable _ (readFixed _ (by simp [key, publicKey]))
    · exact h.writable _ List.mem_cons_self
    · exact fun row hr => h.readable _ (slots.id row hr)
    · exact fun row hr => h.readable _ (slots.next row hr)
    · exact fun slot hs => h.writable _ (slots.pending slot hs)
  · rw [h.layout.firstWord]
    unfold headWord slotFlags
    cases s.input.newestFirst <;> rfl

theorem replay {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry (returnPC l) (canonicalTrace (key (os := os) l s)) s.machine t ∧
      t.pc = returnPC l ∧ t.status = .Running ∧ reg t 0 = 0 ∧ preserved s.machine t ∧
      t.mem = assignSlots s.layout s.input.server (requestedSlots s.input) s.input.opened s.machine.mem := by
  obtain ⟨a, wa, ra, pa, ma, args, keep⟩ := setup h
  have memA : LoopMemory s.layout a.mem s.input.server (slotFlags s.input) := ma.symm ▸ initialLoopMemory h
  have limit : s.input.peerLimit.val ≤ 2^60 := h.wellFormed.valid.1
  have openedBound := h.wellFormed.valid.2.1
  let credit := s.input.peerLimit.val - s.input.opened
  have ec : s.input.opened + credit = s.input.peerLimit.val := by unfold credit; omega
  have registers : RunRegisters a s.layout s.input.opened (s.input.opened+credit) := ec.symm ▸ args
  obtain ⟨t, wt, pt, live, status, kept, memory⟩ :=
    runLoop h.wellFormed (codeApart h (fitsConn h.wellFormed (by decide : openedOffset + 8 ≤ connectionSize)))
      (fun _ hs => codeApart h (fitsStream h.wellFormed hs (by decide : idOffset + 8 ≤ streamSize)))
      a s.input.opened credit s.input.server (slotFlags s.input) (ec.symm ▸ limit)
      (slotNodup h.wellFormed.valid) (slotTable h.wellFormed) ra pa
      ((keptLink keep).trans h.link) registers memA
  exact ⟨t, (wa.append wt).execute pt, pt, live, status, keptTrans keep kept,
    by simpa only [ma] using memory⟩

theorem allResults (os : OS) : Across (registered os) fun l s es t =>
    es = canonicalTrace (key (os := os) l s) ∧
    t.machine.pc = returnPC l ∧ t.machine.status = .Running ∧ reg t.machine 0 = 0 ∧
    preserved s.machine t.machine ∧
    t.machine.mem = assignSlots s.layout s.input.server (requestedSlots s.input) s.input.opened s.machine.mem := by
  intro l s es t h r
  obtain ⟨actual, run, results⟩ := replay h
  obtain ⟨trace, machine⟩ := deterministic r.2.2.2 run
  exact ⟨trace, machine.symm ▸ results⟩

theorem arm64_equal (os : OS) : Baseline.Equal (requirements (registered os)) := by
  apply baseline (registered os)
  · intro l s es t h r
    obtain ⟨_, _, _, status, _, memory⟩ := allResults os l s es t h r
    refine ⟨status, ?_, ?_⟩
    · constructor
      · change t.machine.mem.read64 s.layout.openedWord = _
        rw [memory, assignCount _ _ _ _ _ h.layout.countWord, opened_count,
          ← List.length_map (f := Assignment.slot), plannedSlots]
        rfl
      · intro assignment member
        change t.machine.mem.read64 (s.layout.idWord assignment.slot) = _
        rw [memory]
        exact exactID h.wellFormed _ assignment member
    · constructor
      · intro addr
        change t.machine.mem.perm addr = s.machine.mem.perm addr
        rw [memory]
        exact assignPermissions _ _ _ _ _ _
      · intro addr outside
        change t.machine.mem.read8 addr = s.machine.mem.read8 addr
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
    obtain ⟨_, pc, live, _, kept, _⟩ := allResults os l s es t h r
    exact ⟨pc, live, kept⟩
  · intro l s h
    obtain ⟨t, run, _⟩ := replay h
    exact ⟨canonicalTrace (key (os := os) l s), {s with machine := t}, rfl, rfl, rfl, run⟩
  · intro l s es t h r
    rw [(allResults os l s es t h r).1]
    exact workFits _ _ _ _ (slotNodup h.wellFormed.valid)
  · intro l l' s s' es es' t t' h h' r r' same
    rw [(allResults os l s es t h r).1, (allResults os l' s' es' t' h' r').1]
    exact congrArg canonicalTrace same
  · intro l s es t h r
    obtain ⟨_, _, _, _, kept, _⟩ := allResults os l s es t h r
    change t.machine.trace = s.machine.trace
    simpa only using congrArg (fun q : Machine => q.trace) kept.2

theorem linux_equal : LinuxExpected := arm64_equal .linux
theorem macos_equal : MacosExpected := arm64_equal .macos
theorem windows_equal : WindowsExpected := arm64_equal .windows

end Quic.AssignIDs.ARM64
