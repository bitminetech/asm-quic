import Proofs.QuicStateSizeRVFinish
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered hiding stackBase Ready
set_option maxHeartbeats 4500000
private theorem observedPC {base s e} (h : observeAt base s = some e) :
    s.regs.get? .PC = some e.1 := by
  cases hp : s.regs.get? .PC with
  | none => simp [observeAt,hp] at h
  | some pc =>
    simp [observeAt,hp] at h
    repeat' first | split at h
    all_goals
      first
      | cases h; rfl
      | cases h1 : s.regs.get? .x2 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x9 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x11 <;> simp [h1] at h <;> cases h <;> rfl

private theorem deterministic {base target : Address} {s t u : RAMMachine} {es fs}
    (left : Fetched base s es t) (right : Fetched base s fs u)
    (lp : t.regs.get? .PC = some target) (rp : u.regs.get? .PC = some target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next obs _ _ =>
      exact False.elim (ri _ (by simp) (Option.some.inj ((observedPC obs).symm.trans lp)))
  | next obs step tail ih =>
    cases right with
    | done => exact False.elim (li _ (by simp) (Option.some.inj ((observedPC obs).symm.trans rp)))
    | next obs' step' tail' =>
      cases obs.symm.trans obs'
      cases step.symm.trans step'
      obtain ⟨eq,h⟩ := ih tail' lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩



theorem Segment.unique {base x dest xs ys y z} (a : Segment base x dest xs y)
    (b : Segment base x dest ys z) : xs = ys ∧ y = z := by
  rcases a with ⟨es,p,pc,safe,rfl⟩
  rcases b with ⟨fs,q,qc,away,rfl⟩
  obtain ⟨rfl,rfl⟩ := deterministic p q pc qc safe away
  exact ⟨rfl,rfl⟩

theorem leading (c : Context) :
    prePlan.map (Site.event .linuxRV (buffers c)) = (prefixTrace c).map (toObs c.base) := by
  simp [prePlan,Site.event,prefixTrace,preTrace,saveEvent,startTrace,extentTrace,toObs,atSite,
    buffers,stackBase,Registered.stackBase,stackSize,BitVec.add_comm c.base,BitVec.add_sub_cancel]

theorem trailing (c : Context) (ok : Bool) :
    (postPlan ok).map (Site.event .linuxRV (buffers c)) = (exitTrace c ok).map (toObs c.base) := by
  cases ok <;> simp [postPlan,Site.event,exitTrace,writeTrace,postTrace,restoreEvent,toObs,atSite,
    buffers,stackBase,Registered.stackBase,stackSize,BitVec.add_comm c.base,BitVec.add_sub_cancel]

theorem pcSite (c : Context) (p : Site) :
    (Site.event .linuxRV (buffers c) p).pc = c.base + BitVec.ofNat 64 p.offset := by
  cases p with
  | mk d w data => cases data <;> simp [Site.event,buffers] <;> split <;> rfl

theorem bounded (c : Context) {plan : List Site} {events : List TraceEvent}
    (lim : ∀ x ∈ plan, x.offset < 96)
    (agrees : plan.map (Site.event .linuxRV (buffers c)) = events.map (toObs c.base))
    (e : Entry c n) {ev} (hit : ev ∈ events) :
    (Code c).Contains ev.1 := by
  have mem := List.mem_map_of_mem (f := toObs c.base) hit
  rw [← agrees] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  have same := congrArg Observation.pc eq
  rw [pcSite] at same
  change c.base + BitVec.ofNat 64 x.offset = ev.1 at same
  rw [← same]
  exact inside e.geometry.codeValid (lim x hx)

theorem prepared (e : Entry c n) :
    ∃ u, (registered.enter n c (prePlan.map (Site.event .linuxRV (buffers c))) (embedded c u)) ∧
      AtLayout c n u := by
  obtain ⟨u,run,h⟩ := setup e
  refine ⟨u,⟨rfl,_,run,h.pc,?_,leading c⟩,h⟩
  intro ev hit eq
  have yes := bounded c (by decide +kernel) (leading c) e hit
  apply e.geometry.distinct _ yes
  rw [eq]
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right
    (by change 0 < (Quic.Layout.Registered.fetchImage .linuxRV).length; decide +kernel)⟩

theorem left (e : Entry c n) {t : Quic.Layout.RISCV64.State} {ok : Bool} {u}
    (run : Fetched c.base t.machine (exitTrace c ok) u)
    (abi : NormalReturn c u) :
    registered.leave n c t ((postPlan ok).map (Site.event .linuxRV (buffers c))) (c,u) := by
  refine ⟨rfl,_,run,abi.1,?_,trailing c ok⟩
  intro ev hit eq
  have lim : ∀ x ∈ postPlan ok, x.offset < 96 := by cases ok <;> decide +kernel
  have yes := bounded c lim (trailing c ok) e hit
  rw [eq] at yes
  exact e.geometry.outside _ (by exact List.mem_cons_self) yes

end Quic.StateSize.RISCV64
