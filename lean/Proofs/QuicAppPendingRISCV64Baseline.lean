import Expected.QuicAppPendingRISCV64Baseline
import Proofs.QuicAppPendingRISCV64Portable
import Proofs.QuicAppPendingBaseline

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.AppPending.Baseline (address_contains byteFrame readOwnOutput portableOutput)
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.RISCV64 (Machine bytes mapping key Entry Executes registered DataGrant FetchGrant wordReg observed)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {allow : ReadPolicy}

private theorem ReadGrant.ofData {m : LinuxMapping} {s : RAMMachine} {a : Address} {w : Nat}
    (grant : DataGrant m s a w) (valid : allow (a, w)) (anchored : m = allow.mapping) : ReadGrant allow m s a w :=
  ⟨grant.ordinary, grant.aligned, grant.unmasked, grant.user, grant.translation, valid, anchored⟩

private theorem SiteGrant.ofFetch {m : LinuxMapping} {s : RAMMachine} {base : Address} {off : Nat}
    (grant : FetchGrant m s base off) : SiteGrant m s base off :=
  ⟨grant.aligned, ⟨grant.fetched.word, grant.fetched.low, grant.fetched.upper⟩,
    grant.compressed, grant.landing, grant.multiply, grant.zmmul⟩

private theorem liftSteps {base stop : Address} {s t : RAMMachine} {n : Nat}
    (steps : ExactSteps allow base n s t) (ret : t.regs.get? .PC = some stop)
    (inside : ∀ off ∈ sites, address base off ≠ stop) :
    ∃ es, Executes base stop es s t ∧ es.length = n := by
  induction steps with
  | done => exact ⟨[], .done _ ret, rfl⟩
  | next site pc fetched _ _ _ _ _ ih =>
    obtain ⟨es, tail, len⟩ := ih ret
    exact ⟨_, .step site pc (inside _ site) fetched tail, congrArg Nat.succ len⟩

theorem uniqueExecution {base stop : Address} {s t : RAMMachine} {es : List Access}
    (p : Executes base stop es s t) {u fs} (q : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction p generalizing u fs with
  | done s ret =>
    cases q with
    | done => exact ⟨rfl, rfl⟩
    | step _ pc inside => exact (inside (Option.some.inj (pc.symm.trans ret))).elim
  | @step es s v t off _ pc inside fetched _ ih =>
    cases q with
    | done _ ret => exact (inside (Option.some.inj (pc.symm.trans ret))).elim
    | @step fs _ w _ other _ pc' _ stepped tail =>
      have offsets : off = other := by
        have same := Option.some.inj (pc.symm.trans pc')
        have hi : off < 272 := by
          have bound : sites.all (fun off => off < 272) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp bound off (by assumption))
        have hj : other < 272 := by
          have bound : sites.all (fun off => off < 272) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp bound other (by assumption))
        have eq : BitVec.ofNat 64 off = BitVec.ofNat 64 other := by
          change base + BitVec.ofNat 64 off = base + BitVec.ofNat 64 other at same
          have cancel := congrArg (fun x : Address => x - base) same
          simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using cancel
        have nat := congrArg BitVec.toNat eq
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
          Nat.mod_eq_of_lt (show other < 2^64 by omega)] using nat
      subst other
      rw [fetched] at stepped
      cases stepped
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

private theorem nativeInput {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s : Machine} (e : Entry l a slots s) :
    let allowed : ReadPolicy := ⟨mapping s, (· ∈ readPlan .linuxRV (key l a slots s))⟩
    InvocationReads allowed (mapping s) s.platform.footprint s.cpu a.state a.offset a.selector ∧
    ReadableSlots allowed (mapping s) s.platform.footprint s.cpu
      (connectionAddress (mapping s) a.state a.offset)
      (tableAddress (mapping s) a.state)
      (firstSlot (mapping s) (connectionAddress (mapping s) a.state a.offset)) slots := by
  intro allowed
  let p := key l a slots s
  have conn : connectionAddress (mapping s) a.state a.offset = p.connectionAddress := by
    rw [connectionAddress, read64_bytes]
    rfl
  have table : tableAddress (mapping s) a.state = p.tableAddress := by
    rw [tableAddress, read64_bytes]
    rfl
  have head : firstSlot (mapping s) (connectionAddress (mapping s) a.state a.offset) = p.head := by
    rw [firstSlot, conn, read64_bytes]
    rfl
  have readPlanGrant (r : Address × Nat) (hr : r ∈ readPlan .linuxRV p)
      (t : RAMMachine) (h : BodyFrame s.platform.footprint s.cpu t) :
      ReadGrant allowed (mapping s) t r.1 r.2 :=
    .ofData (e.read t h r hr) hr rfl
  have stateGrant (r : Address × Nat) (hr : r ∈ stateReadPlan p) :=
    readPlanGrant r (by simp [readPlan, hr])
  have connGrant (i : Nat) (hi : i ∈ [8,72,224,1336,2112,2120,2184]) :=
    stateGrant (address p.connectionAddress i, 8) (by
      simp only [stateReadPlan, List.mem_cons, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩)))
  have slotGrant (i : Address) (hi : i ∈ slots) (r : Address × Nat)
      (hr : r ∈ slotReadPlan (slotAddress p.tableAddress i)) :=
    stateGrant r (by
      simp only [stateReadPlan, List.mem_cons, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨i, hi, hr⟩))
  refine ⟨⟨readPlanGrant (a.offset, 8) (by simp [readPlan, p, key, publicInputs]),
      readPlanGrant (a.selector, 8) (by simp [readPlan, p, key, publicInputs]), ?_, ?_, ?_, ?_,
      stateGrant (a.state + 928, 8) List.mem_cons_self, ?_⟩, ?_⟩
  all_goals try rw [conn]
  · exact connGrant 8 (by decide)
  · exact connGrant 1336 (by decide)
  · exact connGrant 72 (by decide)
  · exact connGrant 224 (by decide)
  · exact connGrant 2184 (by decide)
  · rw [conn] at head
    rw [table, head]
    have build {start : Address} {indices : List Address}
        (chain : Quic.Expected.AppPending.Slots (bytes s) p.tableAddress start indices)
        (all : ∀ i ∈ indices, ∀ r ∈ slotReadPlan (slotAddress p.tableAddress i),
          ∀ t, BodyFrame s.platform.footprint s.cpu t → ReadGrant allowed (mapping s) t r.1 r.2) :
        ReadableSlots allowed (mapping s) s.platform.footprint s.cpu p.connectionAddress p.tableAddress start indices := by
      induction chain with
      | «end» => exact .end
      | @next i rest valid next ih =>
        have words (off : Nat) (hi : off ∈ [24,32,48,96,104,120]) :=
          all i (by simp) (address (slotAddress p.tableAddress i) off, 8)
            (by simp only [slotReadPlan, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨off, hi, rfl⟩))
        refine .next valid (words 24 (by decide)) (words 32 (by decide))
          ⟨words 48 (by decide), all i (by simp) (slotAddress p.tableAddress i + 128, 1)
            (by simp [slotReadPlan]), words 104 (by decide), words 96 (by decide),
            words 120 (by decide), connGrant 2120 (by decide), connGrant 2112 (by decide)⟩ ?_
        rw [read64_bytes]
        exact ih (fun k hk r hr t frame => all k (by simp [hk]) r hr t frame)
    exact build e.ownership.chain slotGrant

private theorem writeSites {base : Address} {s : RAMMachine} {off : Nat}
    (site : off ∈ sites) {loc : Address × Nat} (seen : (observed base off s).write = some loc) :
    off = 254 ∨ off = 262 := by
  have all : sites.all (fun i => match expand (instructionAt i) with
      | .STORE .. => i = 254 || i = 262
      | _ => true) = true := by decide +kernel
  have own := List.all_eq_true.mp all off site
  unfold observed at seen
  split at seen <;> try contradiction
  rename_i expanded
  rw [expanded] at own
  simpa using own

private theorem liveDataScope {base stop output : Address} {s t : RAMMachine} {steps : Nat}
    (trace : ExactSteps allow base steps s t) (outputReg : s.regs.get? .x13 = some output)
    (returned : t.regs.get? .PC = some stop) (inside : ∀ off ∈ sites, address base off ≠ stop) :
    ∃ es, Executes base stop es s t ∧
      ∀ e ∈ es, (∀ loc, e.read = some loc → allow loc) ∧
        (∀ loc, e.write = some loc → loc = (output, 8)) := by
  induction trace with
  | done => exact ⟨[], .done _ returned, by simp⟩
  | @next s q t n off site pc fetch _ keepOutput allowed _ _ ih =>
    obtain ⟨es, tail, stores⟩ := ih (keepOutput.trans outputReg) returned
    refine ⟨_, .step site pc (inside _ site) fetch tail, ?_⟩
    intro e found
    rcases List.mem_cons.mp found with rfl | rest
    · refine ⟨fun loc seen => (allowed.live loc seen).allowed, ?_⟩
      intro loc seen
      rcases writeSites site seen with rfl | rfl
      · have result : (observed base 254 s).write = some (output, 8) := by
          simp [observed, expand, instructionAt, Quic.Expected.AppPending.RISCV64.source,
            rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ outputReg,
            show sign_extend (m := 64) (0#12) = 0#64 from rfl]
        exact Option.some.inj (seen.symm.trans result)
      · have result : (observed base 262 s).write = some (output, 8) := by
          simp [observed, expand, instructionAt, Quic.Expected.AppPending.RISCV64.source,
            rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ outputReg,
            show sign_extend (m := 64) (0#12) = 0#64 from rfl]
        exact Option.some.inj (seen.symm.trans result)
    · exact stores e rest

def readPolicy (l : Load .linuxRV) (a : Arguments) (slots : List Address) (s : Machine) : ReadPolicy :=
  ⟨mapping s, (· ∈ readPlan .linuxRV (key l a slots s))⟩

theorem entryOutside {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s : Machine} (e : Entry l a slots s) (off : Nat) (site : off ∈ sites) :
    address l.actualEntry off ≠ returnPC l := by
  let p := key l a slots s
  have bound : sites.all (fun i => i < 272) = true := by decide +kernel
  have hi : off < 272 := of_decide_eq_true (List.all_eq_true.mp bound off site)
  have inCode : (codeRegion .linuxRV p).Contains (address l.actualEntry off) :=
    address_contains _ e.geometry.codeValid hi
  have atRet : (continuationRegion .linuxRV p).Contains (returnPC l) := by
    change _ ≤ (returnPC l).toNat ∧ (returnPC l).toNat < _ + 2
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩
  intro same
  rw [same] at inCode
  exact e.geometry.returnOutside _ inCode atRet

theorem registered_execution {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s : Machine} (e : Entry l a slots s) :
    ∃ es t, registered.run l s es t ∧ es.length ≤ stepBound .linuxRV slots.length ∧
      registered.abi l s t ∧ OutcomeAgrees registered a slots s t ∧ Frame registered a s t ∧
      registered.effects s t ∧ (∀ e ∈ es,
        (∀ loc, e.read = some loc → loc ∈ readPlan .linuxRV (key l a slots s)) ∧
        (∀ loc, e.write = some loc → loc = (a.output, 8))) ∧
      ∃ n, ExactSteps (readPolicy l a slots s) l.actualEntry n s.cpu t.cpu := by
  let p := key l a slots s
  have inside := entryOutside e
  let allowed : ReadPolicy := ⟨mapping s, (· ∈ readPlan .linuxRV p)⟩
  have platform : PrefixPlatform allowed (mapping s) s.platform.footprint l.actualEntry s.cpu :=
    ⟨fun t h off site => .ofFetch (e.fetch t h off site)⟩
  have output : InvocationOutput s.platform.footprint s.cpu a.output (s.platform.physical a.output) :=
    ⟨e.write, e.outputSeparate, e.geometry.aligned _ (by simp [p, key, publicInputs])⟩
  obtain ⟨read, chain⟩ := nativeInput e
  have place : OutputPlacement s.platform.physical a.output (s.platform.physical a.output) :=
    ⟨e.contiguous, e.injectiveOutput⟩
  obtain ⟨n, cpu, steps, count, frame, reached, status, outcome⟩ :=
    fetched_expected s.cpu slots s.platform.physical rfl place platform read output chain
      (by simpa [address] using e.pc) e.arguments.1 e.arguments.2.1 e.arguments.2.2.1
      e.arguments.2.2.2 e.link e.linkAligned
  obtain ⟨es, ran, len⟩ := liftSteps steps reached inside
  obtain ⟨trace, exec, storeScope⟩ := liveDataScope steps e.arguments.2.2.2 reached inside
  obtain ⟨rfl, _⟩ := uniqueExecution ran exec
  let t : Machine := ⟨s.platform, cpu⟩
  have result : OutcomeAgrees registered a slots s t := by
    change Quic.Expected.AppPending.Outcome (bytes s) (bytes t) a.state a.offset a.selector a.output
      (Quic.Expected.AppPending.RISCV64.wordReg cpu .x10) slots
    rw [Quic.Expected.AppPending.RISCV64.wordReg, status]
    exact outcome
  refine ⟨es, t, ⟨rfl, ran⟩, by simpa [len, stepBound] using count, ⟨reached, frame⟩, result, ⟨rfl, ?_⟩, steps.effects, storeScope, n, steps⟩
  intro addr away
  change bytes t addr = bytes s addr
  have memory := result.2
  change bytes t = _ at memory
  rw [memory]
  exact byteFrame (bytes s) a _ e.geometry.outputValid addr away


/-- A caller that resumes on the same RAM machine needs the physical patch,
    including preservation of resident bytes beyond the virtual projection. -/
theorem registered_physical {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s t : Machine} {es : List Access} (e : Entry l a slots s) (run : registered.run l s es t) :
    t.cpu.mem = (Quic.RISCV64.WordRAM.patchWord s.cpu (s.platform.physical a.output)
      (Quic.Expected.AppPending.expected (bytes s) a.state a.offset a.selector slots)).mem := by
  let allowed := readPolicy l a slots s
  have platform : PrefixPlatform allowed (mapping s) s.platform.footprint l.actualEntry s.cpu :=
    ⟨fun t h off site => .ofFetch (e.fetch t h off site)⟩
  have output : InvocationOutput s.platform.footprint s.cpu a.output (s.platform.physical a.output) :=
    ⟨e.write, e.outputSeparate, e.geometry.aligned _ (by simp [key, publicInputs])⟩
  obtain ⟨read, chain⟩ := nativeInput e
  obtain ⟨_, _, steps, _, _, reached, _, patch⟩ :=
    fetched_invocation s.cpu slots platform read output chain
      (by simpa [address] using e.pc) e.arguments.1 e.arguments.2.1 e.arguments.2.2.1
      e.arguments.2.2.2 e.link e.linkAligned
  obtain ⟨_, ran, _⟩ := liftSteps steps reached (entryOutside e)
  rw [(uniqueExecution run.2 ran).2,patch,nativePending_agrees]
  rfl

theorem registered_outcome {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s t : Machine} {es : List Access} (e : Entry l a slots s) (run : registered.run l s es t) :
    es.length ≤ stepBound .linuxRV slots.length ∧ registered.abi l s t ∧
      OutcomeAgrees registered a slots s t ∧ Frame registered a s t ∧ registered.effects s t := by
  obtain ⟨trace, after, exec, rest⟩ := registered_execution e
  obtain ⟨rfl, sameCPU⟩ := uniqueExecution run.2 exec.2
  have samePlatform := run.1.symm.trans exec.1
  have same : t = after := by
    cases t
    cases after
    cases sameCPU
    cases samePlatform
    rfl
  subst after
  exact ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1⟩

theorem registered_independence : PriorIndependent registered := by
  intro l args slots s es t l' args' slots' s' es' t' e e' run run' same
  have left := (registered_outcome e run).2.2.1
  have right := (registered_outcome e' run').2.2.1
  have ml := left.2
  have mr := right.2
  change bytes t = _ at ml
  change bytes t' = _ at mr
  change Quic.Expected.AppPending.read64 (bytes t) args.output =
    Quic.Expected.AppPending.read64 (bytes t') args'.output
  rw [ml, mr, readOwnOutput, readOwnOutput]
  change Quic.Expected.AppPending.expected (bytes s) args.state args.offset args.selector slots =
    Quic.Expected.AppPending.expected (bytes s') args'.state args'.offset args'.selector slots'
  rw [
    portableOutput (bytes s) l.actualEntry (returnPC l) (wordReg s.cpu .x2),
    portableOutput (bytes s') l'.actualEntry (returnPC l') (wordReg s'.cpu .x2)]
  exact congrArg Public.expected same


private theorem eventFetch {l : Load .linuxRV} {p : Public}
    (geometry : Geometry .linuxRV p) (entry : p.entry = l.actualEntry) (off : Nat) (site : off ∈ sites)
    (s : RAMMachine) : Fits (codeRegion .linuxRV p) (observed l.actualEntry off s).pc
      (observed l.actualEntry off s).fetchWidth := by
  have all : sites.all (fun i => i + 4 ≤ imageExtent .linuxRV) = true := by decide +kernel
  have inside := of_decide_eq_true (List.all_eq_true.mp all off site)
  have size : off + 4 ≤ imageExtent .linuxRV := inside
  have extent : imageExtent .linuxRV = 272 := rfl
  have noWrap : p.entry.toNat + off < 2^64 := by
    have valid := geometry.codeValid
    change p.entry.toNat + imageExtent .linuxRV ≤ _ at valid
    omega
  have offFits : off < 2^64 := by omega
  have observePc : (observed l.actualEntry off s).pc = address l.actualEntry off := by
    unfold observed
    split <;> rfl
  have observeWidth : (observed l.actualEntry off s).fetchWidth ≤ 4 := by
    unfold observed
    split <;> dsimp only <;> split <;> decide
  rw [← entry] at observeWidth
  rw [observePc, ← entry]
  simp only [Fits, codeRegion, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt noWrap]
  omega

private theorem traceFetch {l : Load .linuxRV} {p : Public} {s t : RAMMachine} {es : List Access}
    (geometry : Geometry .linuxRV p) (entry : p.entry = l.actualEntry)
    (trace : Executes l.actualEntry (returnPC l) es s t) :
    ∀ event ∈ es, Fits (codeRegion .linuxRV p) event.pc event.fetchWidth := by
  induction trace with
  | done => simp
  | @step es q r t off site _ _ _ _ ih =>
    intro event found
    rcases List.mem_cons.mp found with rfl | later
    · exact eventFetch geometry entry off site q
    · exact ih event later

theorem registered_fetch_scope {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s t : Machine} {es : List Access} (e : Entry l a slots s) (run : registered.run l s es t) :
    ∀ event ∈ es, Fits (codeRegion .linuxRV (key l a slots s)) event.pc event.fetchWidth :=
  traceFetch e.geometry rfl run.2


theorem registered_write_scope {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s t : Machine} {es : List Access} (e : Entry l a slots s) (run : registered.run l s es t) :
    ∀ event ∈ es, ∀ loc, event.write = some loc → loc = (a.output, 8) := by
  obtain ⟨trace, _, exec, _, _, _, _, _, scope, _⟩ := registered_execution e
  obtain ⟨rfl, _⟩ := uniqueExecution run.2 exec.2
  exact fun event seen => (scope event seen).2

theorem registered_scope {l : Load .linuxRV} {a : Arguments} {slots : List Address}
    {s t : Machine} {es : List Access} (e : Entry l a slots s) (run : registered.run l s es t) :
    ∀ event ∈ es, Allowed .linuxRV (key l a slots s) event := by
  obtain ⟨trace, _, exec, _, _, _, _, _, scope, _⟩ := registered_execution e
  obtain ⟨rfl, _⟩ := uniqueExecution run.2 exec.2
  intro event seen
  exact ⟨registered_fetch_scope e run event seen, scope event seen⟩

end Quic.AppPending.RISCV64
