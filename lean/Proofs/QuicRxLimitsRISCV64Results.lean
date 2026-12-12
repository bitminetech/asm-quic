import Proofs.QuicRxLimitsRISCV64Memory

set_option maxHeartbeats 11000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Quic.Baseline (Region)

private def grown (p : Public) (g : Guest) : Guest :=
  { g with machine :=
    if (wordOutcome p.state p.request).decision = .accepted ∧ advances p.state p.request then
      ((g.write64 (address p.buffers.stream 320) (wordOutcome p.state p.request).state.streamSeen).write64
        (address p.buffers.connection 2136) (wordOutcome p.state p.request).state.connectionSeen).machine
    else g.machine }

private def finished (p : Public) (g : Guest) : Guest :=
  { g with machine :=
    if (wordOutcome p.state p.request).decision = .accepted ∧ p.request.declaresFinal ≠ 0 then
      ((grown p g).write64 (address p.buffers.stream 328) (wordOutcome p.state p.request).state.streamFinal).machine
    else (grown p g).machine }

def modifiedGuest (p : Public) (g : Guest) : Guest :=
  (finished p g).write64 p.buffers.output (wordOutcome p.state p.request).decision.transportError

theorem modified_machine (p : Public) (g : Guest) :
    (modifiedGuest p g).machine = modifiedMachine p g := rfl

theorem modified_projection (p : Public) (g : Guest) :
    (modifiedGuest p g).mapping = g.mapping ∧ (modifiedGuest p g).physicalAt = g.physicalAt :=
  ⟨rfl, rfl⟩

private theorem grown_yes (p : Public) (g : Guest)
    (h : (wordOutcome p.state p.request).decision = .accepted ∧ advances p.state p.request) :
    grown p g = (g.write64 (address p.buffers.stream 320)
      (wordOutcome p.state p.request).state.streamSeen).write64 (address p.buffers.connection 2136)
      (wordOutcome p.state p.request).state.connectionSeen := by
  unfold grown
  rw [if_pos h]
  rfl

private theorem grown_no (p : Public) (g : Guest)
    (h : ¬ ((wordOutcome p.state p.request).decision = .accepted ∧ advances p.state p.request)) :
    grown p g = g := by
  unfold grown
  rw [if_neg h]

private theorem finished_yes (p : Public) (g : Guest)
    (h : (wordOutcome p.state p.request).decision = .accepted ∧ p.request.declaresFinal ≠ 0) :
    finished p g = (grown p g).write64 (address p.buffers.stream 328)
      (wordOutcome p.state p.request).state.streamFinal := by
  unfold finished
  rw [if_pos h]
  rfl

private theorem finished_no (p : Public) (g : Guest)
    (h : ¬ ((wordOutcome p.state p.request).decision = .accepted ∧ p.request.declaresFinal ≠ 0)) :
    finished p g = grown p g := by
  unfold finished
  rw [if_neg h]
  rfl

theorem modified_word (p : Public) (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) :
    (modifiedGuest p m).read64 p.buffers.output =
      (reference p.state p.request).decision.transportError := by
  have layout' : WriteLayout p.buffers (finished p m).physicalAt :=
    layout
  unfold modifiedGuest
  rw [read64_written (finished p m) p.buffers layout' _ _ (by simp [writeAddresses]), wordOutcome_eq_reference]

private theorem addressed (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  unfold address
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem state_byte_apart (p : Public) (a : Address)
    (noWrite : ∀ r ∈ mutableWords p, ¬ r.Contains a)
    (loc : Region)
    (hLoc : loc ∈ mutableWords p)
    (hValid : loc.Valid) (width : loc.size = 8) :
    ∀ i < 8, a ≠ address loc.base i := by
  intro i hi eq
  exact noWrite loc hLoc (eq ▸ inside_offset loc hValid (by omega))

private theorem subregion_valid (r : Region) (ok : r.Valid) {off width : Nat}
    (width_ok : 0 < width) (inside : off + width ≤ r.size) :
    (Region.mk (address r.base off) width).Valid :=
  have h := fits_offset r ok inside width_ok
  Nat.le_trans h.2 ok

theorem modified_frame (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (a : Address) (noOutput : ¬ p.buffers.outputRegion.Contains a)
    (noState : ∀ r ∈ mutableWords p, ¬ r.Contains a) :
    (modifiedGuest p m).read8 a = m.read8 a := by
  have outputOff : ∀ i < 8, a ≠ address p.buffers.output i :=
    fun i hi eq => noOutput (eq ▸ inside_offset p.buffers.outputRegion g.outputValid hi)
  have s320 : (Region.mk (address p.buffers.stream 320) 8).Valid :=
    subregion_valid p.buffers.streamRegion g.streamValid (by decide) (by change _ ≤ 352; decide)
  have s328 : (Region.mk (address p.buffers.stream 328) 8).Valid :=
    subregion_valid p.buffers.streamRegion g.streamValid (by decide) (by change _ ≤ 352; decide)
  have c2136 : (Region.mk (address p.buffers.connection 2136) 8).Valid :=
    subregion_valid p.buffers.connectionRegion g.connectionValid (by decide) (by change _ ≤ 2520; decide)
  have apart320 := state_byte_apart p a noState _ (by simp [mutableWords, streamSeenOffset]) s320 rfl
  have apart328 := state_byte_apart p a noState _ (by simp [mutableWords, streamFinalOffset]) s328 rfl
  have apart2136 := state_byte_apart p a noState _ (by simp [mutableWords, connectionSeenOffset]) c2136 rfl
  have layout' : WriteLayout p.buffers (finished p m).physicalAt :=
    layout
  have layoutGrown : WriteLayout p.buffers (grown p m).physicalAt :=
    layout
  unfold modifiedGuest
  rw [read8_outside (finished p m) p.buffers layout' p.buffers.output _ _ (by simp [writeAddresses]) outputOff]
  have growth : (grown p m).read8 a = m.read8 a := by
    by_cases grow : (wordOutcome p.state p.request).decision = .accepted ∧ advances p.state p.request
    · rw [grown_yes p m grow, read8_outside (m.write64 (address p.buffers.stream 320) _)
        p.buffers layout (address p.buffers.connection 2136) _ _ (by simp [writeAddresses]) apart2136,
        read8_outside m p.buffers layout (address p.buffers.stream 320)
          _ _ (by simp [writeAddresses]) apart320]
    · rw [grown_no p m grow]
  by_cases finish : (wordOutcome p.state p.request).decision = .accepted ∧ p.request.declaresFinal ≠ 0
  · rw [finished_yes p m finish, read8_outside (grown p m) p.buffers layoutGrown
      (address p.buffers.stream 328) _ _ (by simp [writeAddresses]) apart328, growth]
  · rw [finished_no p m finish, growth]

theorem modified_rejected (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (a : Address) (inSlots : p.buffers.streamRegion.Contains a ∨
      p.buffers.connectionRegion.Contains a)
    (rejected : (reference p.state p.request).decision ≠ .accepted) :
    (modifiedGuest p m).read8 a = m.read8 a := by
  have fromStream := (List.pairwise_cons.mp g.separate).1 p.buffers.outputRegion (by simp)
  have fromConnection := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    p.buffers.outputRegion (by simp)
  have noOutput : ¬ p.buffers.outputRegion.Contains a :=
    inSlots.elim (fromStream a) (fromConnection a)
  unfold modifiedGuest
  have rejectedWord : (wordOutcome p.state p.request).decision ≠ .accepted := by
    rw [wordOutcome_eq_reference]
    exact rejected
  rw [finished_no p m (fun h => rejectedWord h.1), grown_no p m (fun h => rejectedWord h.1),
    wordOutcome_eq_reference]
  apply read8_outside _ p.buffers layout p.buffers.output _ _ (by simp [writeAddresses])
  exact fun _ hi eq => noOutput (eq ▸ inside_offset _ g.outputValid hi)

private theorem apart_regions {r q : Region} (rv : r.Valid) (qv : q.Valid)
    {a b : Address} (af : Fits r a 8) (bf : Fits q b 8) (apart : r.Disjoint q) :
    ∀ i j, i < 8 → j < 8 → address a i ≠ address b j := by
  intro i j hi hj eq
  exact apart _ (fits_contains r rv af hi) (eq.symm ▸ fits_contains q qv bf hj)

private theorem same_base_apart (base : Address) (u v : Nat) (small : u + 8 < 2^64)
    (small' : v + 8 < 2^64) (apart : u + 8 ≤ v ∨ v + 8 ≤ u) :
    ∀ i j, i < 8 → j < 8 → address (address base u) i ≠ address (address base v) j := by
  intro i j hi hj eq
  rw [addressed, addressed] at eq
  unfold address at eq
  have heq := congrArg (fun a : Address => a - base) eq
  have offsets : BitVec.ofNat 64 (u + i) = BitVec.ofNat 64 (v + j) := by
    have h (w : Word) : base + w - base = w := by bv_omega
    simp only [h] at heq
    exact heq
  have vals := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show u + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show v + j < 2^64 by omega)] at vals
  omega

private theorem write_streamSeen (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (val : Word) :
    readState (m.write64 (address p.buffers.stream 320) val).read64 p.buffers =
      {readState m.read64 p.buffers with streamSeen := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset]
  rw [read64_written _ p.buffers layout _ _ (by simp [writeAddresses])]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 320) (address p.buffers.stream 328) _ (by simp [writeAddresses])
    (same_base_apart _ 328 320 (by decide) (by decide) (by decide))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 320) (address p.buffers.stream 336) _ (by simp [writeAddresses])
    (same_base_apart _ 336 320 (by decide) (by decide) (by decide))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 320) (address p.buffers.connection 2136) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 320) (address p.buffers.connection 2128) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]

private theorem write_streamFinal (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (val : Word) :
    readState (m.write64 (address p.buffers.stream 328) val).read64 p.buffers =
      {readState m.read64 p.buffers with streamFinal := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset]
  rw [read64_written _ p.buffers layout _ _ (by simp [writeAddresses])]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 328) (address p.buffers.stream 320) _ (by simp [writeAddresses])
    (same_base_apart _ 320 328 (by decide) (by decide) (by decide))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 328) (address p.buffers.stream 336) _ (by simp [writeAddresses])
    (same_base_apart _ 336 328 (by decide) (by decide) (by decide))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 328) (address p.buffers.connection 2136) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]
  rw [read64_outside _ p.buffers layout (address p.buffers.stream 328) (address p.buffers.connection 2128) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.streamValid (cf _ (by decide)) (sf _ (by decide)) (disjoint_symm h))]

private theorem write_connectionSeen (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (val : Word) :
    readState (m.write64 (address p.buffers.connection 2136) val).read64 p.buffers =
      {readState m.read64 p.buffers with connectionSeen := val} := by
  have h := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset]
  rw [read64_written _ p.buffers layout _ _ (by simp [writeAddresses])]
  rw [read64_outside _ p.buffers layout (address p.buffers.connection 2136) (address p.buffers.stream 320) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ p.buffers layout (address p.buffers.connection 2136) (address p.buffers.stream 328) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ p.buffers layout (address p.buffers.connection 2136) (address p.buffers.stream 336) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.connectionValid (sf _ (by decide)) (cf _ (by decide)) h)]
  rw [read64_outside _ p.buffers layout (address p.buffers.connection 2136) (address p.buffers.connection 2128) _ (by simp [writeAddresses])
    (same_base_apart _ 2128 2136 (by decide) (by decide) (by decide))]

private theorem write_output (p : Public) (g : Geometry .linuxRV p)
    (m : Guest) (layout : WriteLayout p.buffers m.physicalAt) (val : Word) :
    readState (m.write64 p.buffers.output val).read64 p.buffers = readState m.read64 p.buffers := by
  have hs := (List.pairwise_cons.mp g.separate).1 p.buffers.outputRegion (by simp)
  have hc := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    p.buffers.outputRegion (by simp)
  have sf (off : Nat) (bound : off + 8 ≤ 352) :
      Fits p.buffers.streamRegion (address p.buffers.stream off) 8 :=
    fits_offset _ g.streamValid bound (by decide)
  have cf (off : Nat) (bound : off + 8 ≤ 2520) :
      Fits p.buffers.connectionRegion (address p.buffers.connection off) 8 :=
    fits_offset _ g.connectionValid bound (by decide)
  have ofit : Fits p.buffers.outputRegion p.buffers.output 8 := by
    change p.buffers.output.toNat ≤ p.buffers.output.toNat ∧
      p.buffers.output.toNat + 8 ≤ p.buffers.output.toNat + 8
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  simp only [readState, streamSeenOffset, streamFinalOffset, streamMaxOffset,
    connectionSeenOffset, connectionMaxOffset]
  rw [read64_outside _ p.buffers layout p.buffers.output (address p.buffers.stream 320) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ p.buffers layout p.buffers.output (address p.buffers.stream 328) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ p.buffers layout p.buffers.output (address p.buffers.stream 336) _ (by simp [writeAddresses])
    (apart_regions g.streamValid g.outputValid (sf _ (by decide)) ofit hs)]
  rw [read64_outside _ p.buffers layout p.buffers.output (address p.buffers.connection 2136) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.outputValid (cf _ (by decide)) ofit hc)]
  rw [read64_outside _ p.buffers layout p.buffers.output (address p.buffers.connection 2128) _ (by simp [writeAddresses])
    (apart_regions g.connectionValid g.outputValid (cf _ (by decide)) ofit hc)]

theorem modified_state (p : Public) (g : Geometry .linuxRV p) (m : Guest) (layout : WriteLayout p.buffers m.physicalAt)
    (stateEq : readState m.read64 p.buffers = p.state) :
    readState (modifiedGuest p m).read64 p.buffers = (reference p.state p.request).state := by
  rw [← wordOutcome_eq_reference]
  have layout' : WriteLayout p.buffers (finished p m).physicalAt :=
    layout
  have layoutGrown : WriteLayout p.buffers (grown p m).physicalAt :=
    layout
  let out := wordOutcome p.state p.request
  have growState :
      readState (grown p m).read64 p.buffers =
        if out.decision = .accepted ∧ advances p.state p.request then
          { p.state with streamSeen := out.state.streamSeen, connectionSeen := out.state.connectionSeen }
        else p.state := by
    by_cases grow : out.decision = .accepted ∧ advances p.state p.request
    · rw [if_pos grow, grown_yes p m grow, write_connectionSeen p g (m.write64 (address p.buffers.stream 320) out.state.streamSeen)
        layout, write_streamSeen p g m layout, stateEq]
    · rw [if_neg grow, grown_no p m grow, stateEq]
  have finalState :
      readState (finished p m).read64 p.buffers =
        if out.decision = .accepted ∧ p.request.declaresFinal ≠ 0 then
          { readState (grown p m).read64 p.buffers with streamFinal := out.state.streamFinal }
        else readState (grown p m).read64 p.buffers := by
    by_cases finish : out.decision = .accepted ∧ p.request.declaresFinal ≠ 0
    · rw [if_pos finish, finished_yes p m finish]
      exact write_streamFinal p g (grown p m) layoutGrown out.state.streamFinal
    · rw [if_neg finish, finished_no p m finish]
  unfold modifiedGuest
  rw [write_output p g (finished p m) layout', finalState, growState]
  unfold out wordOutcome
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · by_cases advance : advances p.state p.request <;>
          by_cases terminal : p.request.declaresFinal ≠ 0
        all_goals simp only [eq_self, true_and, advance, terminal, if_true, if_false]
        all_goals try rw [if_pos terminal]
        all_goals rfl

end Quic.RxLimits.RISCV64
