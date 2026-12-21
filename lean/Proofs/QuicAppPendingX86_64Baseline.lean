import Expected.QuicAppPendingX86_64Baseline
import Proofs.QuicAppPendingX86_64Run
import Proofs.QuicAppPendingX86_64Fetch
import Proofs.QuicAppPendingX86_64Quiet
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.X86_64

open X86
open Quic.Baseline
open Quic.AppPending.Baseline (address_contains byteFrame readOwnOutput portableOutput)
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS Entry Executes registered key)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem liftSteps {base stop : Val} {s t : Cpu} {n : Nat}
    (steps : ExactSteps base n s t) (ret : t.rip = stop)
    (inside : ∀ off < image.length, address base off ≠ stop) :
    ∃ es, Executes base stop es s t ∧ es.length = n := by
  induction steps with
  | done => exact ⟨[], .done _ ret, rfl⟩
  | next live loaded pc fit decoded _ _ ih =>
    obtain ⟨es, tail, len⟩ := ih ret
    obtain ⟨within, fetched⟩ := fetchExact loaded pc fit decoded
    exact ⟨_, .next live (pc ▸ inside _ within) fetched tail, congrArg Nat.succ len⟩

private theorem correspondingChain (m : Mem) (table : Val) {head : Val} {slots : List Val}
    (chain : Quic.Expected.AppPending.Slots m.read table head slots) : SlotChain m table head slots := by
  induction chain with
  | «end» => exact .end
  | @next slot rest valid next ih =>
    apply SlotChain.next valid
    rw [read64_bytes]
    exact ih

theorem uniqueExecution {base stop : Val} {s t : Cpu} {es : List Access}
    (left : Executes base stop es s t) {u fs} (right : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction left generalizing u fs with
  | done s ret =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside => exact (inside ret).elim
  | next _ inside fetched _ ih =>
    cases right with
    | done _ ret => exact (inside ret).elim
    | next _ _ fetched' tail =>
      rw [fetched] at fetched'
      cases Option.some.inj fetched'
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem registered_with_patch {os : OS} {l : Load os.profile}
    {a : Arguments} {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∃ n es t, ExactSteps l.actualEntry n s t ∧ Executes l.actualEntry (returnPC l) es s t ∧
      es.length ≤ stepBound os.profile slots.length ∧ (registered os).abi l s t ∧
      OutcomeAgrees (registered os) a slots s t ∧ (registered os).effects s t ∧
      t.mem = s.mem.writeSize .q a.output
        (Quic.Expected.AppPending.expected s.mem.read a.state a.offset a.selector slots) := by
  let p := key os l a slots s
  have table : tablePointer s = p.tableAddress := by
    unfold tablePointer readWord
    simp only [Regs.get, e.arguments.1, read64_bytes, BitVec.add_zero]
    rfl
  have head : headSlot s = p.head := by
    unfold headSlot readWord selected selectedMode connPointer
    simp only [Regs.get, read64_bytes, BitVec.add_zero, e.arguments.1, e.arguments.2.1]
    simp only [readWord, Regs.get, read64_bytes, BitVec.add_zero, e.arguments.2.1]
    rw [show a.offset + (0 : Val) = a.offset from BitVec.add_zero _]
    rfl
  have chain : SlotChain s.mem (tablePointer s) (headSlot s) slots := by
    rw [table, head]
    exact correspondingChain _ _ e.ownership.chain
  have inCode (i : Nat) (hi : i < image.length) :
      (codeRegion os.profile p).Contains (address l.actualEntry i) :=
    address_contains _ e.geometry.codeValid (by simpa [codeRegion, imageSize] using hi)
  have stopIn : (continuationRegion os.profile p).Contains (returnPC l) := by
    change (returnPC l).toNat ≤ (returnPC l).toNat ∧
      (returnPC l).toNat < (returnPC l).toNat + returnWidth os.profile
    cases os <;> simp [OS.profile, returnWidth]
  have inside (i : Nat) (hi : i < image.length) : address l.actualEntry i ≠ returnPC l := by
    intro equal
    have hit := inCode i hi
    rw [equal] at hit
    exact e.geometry.returnOutside _ hit stopIn
  have apart (r : Region) (member : r ∈ [p.args.stateRegion, p.args.offsetRegion, p.args.selectorRegion,
      codeRegion os.profile p, stackRegion os.profile p, continuationRegion os.profile p])
      {addr : Val} (loc : r.Contains addr) (j : Nat) (hj : j < 8) :
      addr ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    rw [e.arguments.2.2.2]
    intro equal
    apply e.geometry.outputSeparate r member _ (address_contains _ e.geometry.outputValid hj)
    change r.Contains (a.output + BitVec.ofNat 64 j)
    rwa [← equal]
  have codeApart (i : Nat) (hi : i < image.length) (j : Nat) (hj : j < 8) :
      address l.actualEntry i ≠ s.regs.rcx + BitVec.ofNat 64 j :=
    apart _ (by simp) (inCode i hi) j hj
  have stackApart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j :=
    apart _ (by simp) (address_contains (stackRegion os.profile p) e.geometry.stackValid
      (by simpa [stackRegion, stackSize] using hi)) j hj
  have code : CanonicalCode l.actualEntry := by
    intro i hi
    apply e.codeCanonical
    cases os <;> exact hi
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := e.returnWord ▸ e.returnCanonical
  obtain ⟨n, t, steps, bound, live, reached, status, saved, mem⟩ :=
    fetched_invocation l.actualEntry s slots code e.image e.live (by simpa [address] using e.pc)
      chain codeApart stackApart ret
  rw [e.returnWord] at reached
  obtain ⟨es, exec, length⟩ := liftSteps steps reached inside
  obtain ⟨df, oracle, others⟩ := quietSteps steps
  refine ⟨n, es, t, steps, exec, ?_, ⟨reached, live, congrArg Regs.rsp saved, ?_⟩, ?_, oracle.symm, ?_⟩
  · rw [length]
    cases os <;> exact bound
  · refine ⟨?_, df, oracle, ?_⟩
    · intro r h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      have same := congrArg (fun regs : Regs => regs.get r) saved
      cases r <;> first | contradiction | exact same
    · have frame := congrArg (fun c : Cpu =>
        {c with regs := s.regs, rip := s.rip, flags := s.flags,
                mem := s.mem, oracle := s.oracle, ms := none}) others
      have original : {s with ms := none} = s := by
        rw [← e.live]
      rw [live]
      exact frame.trans original
  · have outcome : Quic.Expected.AppPending.Outcome s.mem.read t.mem.read
        s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx t.regs.rax slots :=
      ⟨status, by rw [mem, write64_bytes, entryPending_agrees]⟩
    simpa only [OutcomeAgrees, registered, e.arguments.1, e.arguments.2.1,
      e.arguments.2.2.1, e.arguments.2.2.2] using outcome
  · rw [mem,entryPending_agrees,e.arguments.1,e.arguments.2.1,e.arguments.2.2.1,e.arguments.2.2.2]

theorem registered_execution {os : OS} {l : Load os.profile}
    {a : Arguments} {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∃ n es t, ExactSteps l.actualEntry n s t ∧ Executes l.actualEntry (returnPC l) es s t ∧
      es.length ≤ stepBound os.profile slots.length ∧ (registered os).abi l s t ∧
      OutcomeAgrees (registered os) a slots s t ∧ (registered os).effects s t := by
  obtain ⟨n, es, t, steps, run, bound, abi, outcome, effects, _⟩ := registered_with_patch e
  exact ⟨n, es, t, steps, run, bound, abi, outcome, effects⟩

theorem registered_physical {os : OS} {l : Load os.profile}
    {a : Arguments} {slots : List Val} {s t : Cpu} {es : List Access}
    (e : Entry os l a slots s) (run : Executes l.actualEntry (returnPC l) es s t) :
    t.mem = s.mem.writeSize .q a.output
        (Quic.Expected.AppPending.expected s.mem.read a.state a.offset a.selector slots) := by
  obtain ⟨_, _, _, _, actual, _, _, _, _, memory⟩ := registered_with_patch e
  rw [(uniqueExecution run actual).2]
  exact memory

theorem registered_outcome {os : OS} {l : Load os.profile}
    {a : Arguments} {slots : List Val} {s t : Cpu} {es : List Access}
    (e : Entry os l a slots s) (run : Executes l.actualEntry (returnPC l) es s t) :
    es.length ≤ stepBound os.profile slots.length ∧ (registered os).abi l s t ∧
      OutcomeAgrees (registered os) a slots s t ∧ Frame (registered os) a s t ∧
      (registered os).effects s t := by
  obtain ⟨_, trace, after, _, exec, bound, abi, result, effects⟩ := registered_execution e
  obtain ⟨rfl, rfl⟩ := uniqueExecution run exec
  refine ⟨bound, abi, result, ⟨trivial, ?_⟩, effects⟩
  intro addr away
  change t.mem.read addr = s.mem.read addr
  have memory := result.2
  change t.mem.read = _ at memory
  rw [memory]
  exact byteFrame s.mem.read a _ e.geometry.outputValid addr away

theorem registered_independence (os : OS) : PriorIndependent (registered os) := by
  intro l args slots s es t l' args' slots' s' es' t' e e' run run' same
  have left := (registered_outcome e run).2.2.1.2
  have right := (registered_outcome e' run').2.2.1.2
  change t.mem.read = _ at left
  change t'.mem.read = _ at right
  change Quic.Expected.AppPending.read64 t.mem.read args.output =
    Quic.Expected.AppPending.read64 t'.mem.read args'.output
  rw [left, right, readOwnOutput, readOwnOutput]
  change Quic.Expected.AppPending.expected s.mem.read args.state args.offset args.selector slots =
    Quic.Expected.AppPending.expected s'.mem.read args'.state args'.offset args'.selector slots'
  rw [portableOutput s.mem.read l.actualEntry (returnPC l) s.regs.rsp,
    portableOutput s'.mem.read l'.actualEntry (returnPC l') s'.regs.rsp]
  exact congrArg Public.expected same

end Quic.AppPending.X86_64
