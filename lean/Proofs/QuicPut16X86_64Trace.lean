import Requirements.QuicPut16X86_64Equal
import Proofs.QuicPut16X86_64

namespace Quic.Put16.X86_64
open X86

/-- Observations read from the actual fetched execution prefixes. -/
def fetchedObservations (base : Val) (s : Cpu) : List (Option Val) × List (Option Val) :=
  ((List.range 5).map fun i => (runFetched base s i).map Cpu.rip,
   [(runFetched base s 0).map (fun t => t.regs.rdi),
    (runFetched base s 2).map (fun t => t.regs.rsi),
    (runFetched base s 4).map (fun t => t.regs.rsp)])

theorem fetched_prefix (base : Val) (s : Cpu) (entry : Entry base s) (n : Nat) (hn : n ≤ 5) :
    runFetched base s n = some (executePrefix n s) := by
  apply runFetched_ready s base _ n hn
  intro i hi
  by_cases before : i < 3
  · exact fetch_before_store s base entry.live entry.image entry.ip i before
  · have cases : i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl
    · exact (fetch_after_store s base entry.live entry.image entry.ip entry.codeOutput).1
    · exact (fetch_after_store s base entry.live entry.image entry.ip entry.codeOutput).2

theorem prefix_rsi2 (s : Cpu) (live : s.ms = none) :
    (executePrefix 2 s).regs.rsi = s.regs.rsi := by
  have a := load_effect s live
  have b := rotate_effect (executePrefix 1 s) (by simpa [executePrefix, instructions] using a.2.2.2)
  rw [executePrefix_step s 1 (by decide)]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [b.1]
  have regs : (executePrefix 1 s).regs = {s.regs with rcx := (s.mem.readSize .d s.regs.rdi) &&& 0xffffffff#64} := by
    simpa [executePrefix, instructions] using a.1
  simp [regs]

theorem prefix_rip (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n < 5) :
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) := by
  by_cases early : n < 3
  · exact (prefix_before_store s live n early).2.2
  have prior := prefix_before_store s live 2 (by decide)
  have st := store_effect (executePrefix 2 s) prior.2.1
  have ip3 : (executePrefix 3 s).rip = s.rip + 9#64 := by
    rw [executePrefix_step s 2 (by decide)]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [st.2.1, prior.2.2]
    simp [offsets, BitVec.add_assoc]
  have live3 : (executePrefix 3 s).ms = none := by
    rw [executePrefix_step s 2 (by decide)]
    simpa [instructions] using st.2.2.2
  have ip4 : (executePrefix 4 s).rip = s.rip + 11#64 := by
    rw [executePrefix_step s 3 (by decide)]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [status_ip _ live3, ip3]
    simp [BitVec.add_assoc]
  have cases : n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl
  · simpa [offsets] using ip3
  · simpa [offsets] using ip4

theorem fetched_observations_match (base : Val) (s : Cpu) (entry : Entry base s) :
    fetchedObservations base s = ((observations base s).1.map some, (observations base s).2.map some) := by
  have pcs : (List.range 5).map (fun i => (runFetched base s i).map Cpu.rip) =
      (offsets.map (fun off => base + BitVec.ofNat 64 off)).map some := by
    have rhs : (offsets.map (fun off => base + BitVec.ofNat 64 off)).map some =
        (List.range 5).map (fun i => some (base + BitVec.ofNat 64 offsets[i]!)) := by rfl
    rw [rhs]
    apply List.map_congr_left
    intro i member
    have bound : i < 5 := List.mem_range.mp member
    rw [fetched_prefix base s entry i (by omega)]
    simp only [Option.map_some]
    rw [prefix_rip s entry.live i bound, entry.ip]
  have rsi := prefix_rsi2 s entry.live
  have rsp : (executePrefix 4 s).regs.rsp = s.regs.rsp := by
    have body := (body_effect s entry.live).2.1
    change (executeBody s).regs = _ at body
    change (executeBody s).regs.rsp = _
    rw [body]
  simp only [fetchedObservations, observations, pcs, fetched_prefix base s entry 0 (by decide),
    fetched_prefix base s entry 2 (by decide), fetched_prefix base s entry 4 (by decide),
    Option.map_some, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true]
  exact ⟨trivial, rfl, congrArg some rsi, congrArg some rsp⟩

theorem fetched_observations_public (b₁ b₂ : Val) (s₁ s₂ : Cpu)
    (e₁ : Entry b₁ s₁) (e₂ : Entry b₂ s₂) (pub : PublicEquivalent b₁ b₂ s₁ s₂) :
    fetchedObservations b₁ s₁ = fetchedObservations b₂ s₂ := by
  rw [fetched_observations_match b₁ s₁ e₁, fetched_observations_match b₂ s₂ e₂]
  rcases pub with ⟨rfl, hdi, hsi, hsp⟩
  simp [observations, hdi, hsi, hsp]

#print axioms fetched_observations_match
end Quic.Put16.X86_64
